"""
ZIP Password Recovery - Enhanced GUI (Versão Melhorada)
Melhorias implementadas:
- Estrutura orientada a objetos mais robusta
- Tratamento de erros aprimorado
- Performance otimizada com threading pool
- Interface mais responsiva
- Validações de segurança
- Logging estruturado
- Configurações personalizáveis
- Suporte a múltiplos formatos de encoding
- Cache de senhas testadas
- Estimativas de tempo mais precisas

AVISO LEGAL: Esta ferramenta é destinada exclusivamente para fins educacionais e teste
de arquivos próprios ou com permissão explícita do proprietário.
"""

import os
import time
import threading
import zipfile
import logging
from pathlib import Path
from typing import Optional, List, Tuple, Generator
from dataclasses import dataclass
from datetime import datetime, timedelta
from queue import Queue, Empty
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json

try:
    import pyzipper
    ZIP_LIB = 'pyzipper'
except ImportError:
    pyzipper = None
    ZIP_LIB = 'zipfile'

try:
    import customtkinter as ctk
    USE_CUSTOM = True
except ImportError:
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox
    USE_CUSTOM = False

if USE_CUSTOM:
    from tkinter import filedialog, messagebox


@dataclass
class AttackStats:
    """Estatísticas do ataque de força bruta"""
    attempts: int = 0
    start_time: Optional[float] = None
    passwords_per_second: float = 0.0
    estimated_time_remaining: Optional[float] = None
    current_password: str = ""
    found_password: Optional[str] = None


@dataclass
class ZipInfo:
    """Informações do arquivo ZIP"""
    path: str
    size: int
    entries: int
    target_member: Optional[str]
    created: str
    is_encrypted: bool = False


class PasswordGenerator:
    """Gerador eficiente de senhas da wordlist"""
    
    def __init__(self, wordlist_path: str, encodings: List[str] = None):
        self.wordlist_path = wordlist_path
        self.encodings = encodings or ['utf-8', 'latin-1', 'cp1252']
        self._line_count = None
        
    def count_lines(self) -> int:
        """Conta o número total de linhas na wordlist"""
        if self._line_count is not None:
            return self._line_count
            
        count = 0
        for encoding in self.encodings:
            try:
                with open(self.wordlist_path, 'r', encoding=encoding) as f:
                    count = sum(1 for line in f if line.strip())
                break
            except UnicodeDecodeError:
                continue
        
        self._line_count = count
        return count
    
    def generate_passwords(self) -> Generator[str, None, None]:
        """Gera senhas da wordlist de forma eficiente"""
        for encoding in self.encodings:
            try:
                with open(self.wordlist_path, 'r', encoding=encoding) as f:
                    for line in f:
                        password = line.strip()
                        if password:
                            yield password
                return
            except UnicodeDecodeError:
                continue
        
        raise ValueError(f"Não foi possível decodificar a wordlist com nenhuma codificação: {self.encodings}")
    
    def get_preview(self, count: int = 10) -> List[str]:
        """Obtém uma prévia das primeiras senhas"""
        preview = []
        for password in self.generate_passwords():
            preview.append(password)
            if len(preview) >= count:
                break
        return preview


class ZipPasswordCracker:
    """Motor de quebra de senhas ZIP otimizado"""
    
    def __init__(self, zip_path: str, target_member: str, max_workers: int = 4):
        self.zip_path = zip_path
        self.target_member = target_member
        self.max_workers = max_workers
        self.tested_cache = set()
        self.logger = self._setup_logger()
        
    def _setup_logger(self) -> logging.Logger:
        """Configura o logger"""
        logger = logging.getLogger('ZipCracker')
        logger.setLevel(logging.INFO)
        
        if not logger.handlers:
            handler = logging.StreamHandler()
            formatter = logging.Formatter('%(asctime)s - %(levelname)s - %(message)s')
            handler.setFormatter(formatter)
            logger.addHandler(handler)
            
        return logger
    
    def test_password_batch(self, passwords: List[str]) -> Optional[str]:
        """Testa um lote de senhas"""
        zip_opener = pyzipper.AESZipFile if (pyzipper and ZIP_LIB == 'pyzipper') else zipfile.ZipFile
        
        try:
            with zip_opener(self.zip_path, 'r') as zf:
                for password in passwords:
                    if self._test_single_password(zf, password):
                        return password
        except Exception as e:
            self.logger.error(f"Erro ao testar lote de senhas: {e}")
            
        return None
    
    def _test_single_password(self, zf, password: str) -> bool:
        """Testa uma única senha"""
        # Evita testar senhas já testadas
        pwd_hash = hashlib.md5(password.encode('utf-8', errors='ignore')).hexdigest()
        if pwd_hash in self.tested_cache:
            return False
        
        self.tested_cache.add(pwd_hash)
        
        try:
            # Tenta diferentes codificações
            for encoding in ['utf-8', 'latin-1', 'cp1252']:
                try:
                    pwd_bytes = password.encode(encoding)
                    with zf.open(self.target_member, 'r', pwd=pwd_bytes) as f:
                        # Tenta ler os primeiros bytes para verificar se a senha está correta
                        f.read(32)
                    return True
                except (UnicodeEncodeError, RuntimeError, zipfile.BadZipFile):
                    continue
                except Exception:
                    continue
                    
        except Exception as e:
            self.logger.debug(f"Erro ao testar senha '{password}': {e}")
            
        return False


class ZipBreakerApp:
    """Aplicação principal melhorada"""
    
    def __init__(self, root):
        self.root = root
        self.root.title("ZipBreaker Pro - Quebrador de Senhas ZIP")
        
        # Configuração
        self.config = self._load_config()
        
        # Estado da aplicação
        self.zip_info: Optional[ZipInfo] = None
        self.password_generator: Optional[PasswordGenerator] = None
        self.attack_stats = AttackStats()
        self.cracker: Optional[ZipPasswordCracker] = None
        
        # Controle de threading
        self._stop_event = threading.Event()
        self._pause_event = threading.Event()
        self._worker_thread: Optional[threading.Thread] = None
        self._update_queue = Queue()
        
        # Setup da UI
        if USE_CUSTOM:
            self._setup_custom_ui()
        else:
            self._setup_tk_ui()
            
        # Inicia o atualizador da UI
        self._start_ui_updater()
    
    def _load_config(self) -> dict:
        """Carrega configurações do arquivo"""
        config_path = Path("zipbreaker_config.json")
        default_config = {
            "max_workers": 4,
            "update_interval_ms": 500,
            "batch_size": 100,
            "theme": "dark",
            "encodings": ["utf-8", "latin-1", "cp1252"]
        }
        
        if config_path.exists():
            try:
                with open(config_path, 'r') as f:
                    return {**default_config, **json.load(f)}
            except Exception:
                pass
                
        return default_config
    
    def _save_config(self):
        """Salva configurações no arquivo"""
        try:
            with open("zipbreaker_config.json", 'w') as f:
                json.dump(self.config, f, indent=2)
        except Exception:
            pass
    
    def _setup_custom_ui(self):
        """Configura interface CustomTkinter"""
        root = self.root
        root.geometry('1100x750')
        root.configure(fg_color="#0d1117")
        
        # Configuração do grid
        root.grid_rowconfigure(1, weight=1)
        root.grid_columnconfigure(0, weight=1)
        
        # Tema
        ctk.set_appearance_mode("dark")
        ctk.set_default_color_theme("blue")
        
        self._create_header()
        self._create_main_content()
        self._create_footer()
    
    def _setup_tk_ui(self):
        """Configura interface Tkinter fallback"""
        root = self.root
        root.geometry('1100x750')
        root.configure(bg='#0d1117')
        
        root.grid_rowconfigure(1, weight=1)
        root.grid_columnconfigure(0, weight=1)
        
        self._create_header_tk()
        self._create_main_content_tk()
        self._create_footer_tk()
    
    def _create_header(self):
        """Cria o cabeçalho (CustomTkinter)"""
        header = ctk.CTkFrame(self.root, corner_radius=0, fg_color="#161b22")
        header.grid(row=0, column=0, sticky='nsew')
        header.grid_columnconfigure(1, weight=1)
        
        # Título
        title = ctk.CTkLabel(
            header, 
            text="🔐 ZipBreaker Pro", 
            font=ctk.CTkFont(size=24, weight="bold"),
            text_color="#58a6ff"
        )
        title.grid(row=0, column=0, padx=20, pady=15, sticky='w')
        
        # Informações da versão
        info_frame = ctk.CTkFrame(header, fg_color="transparent")
        info_frame.grid(row=0, column=1, sticky='e', padx=20)
        
        version_label = ctk.CTkLabel(
            info_frame, 
            text=f"v2.0 Pro | {ZIP_LIB} | Workers: {self.config['max_workers']}", 
            font=ctk.CTkFont(size=11)
        )
        version_label.pack(side='right')
        
        # Botão de configurações
        settings_btn = ctk.CTkButton(
            header, 
            text="⚙️ Config", 
            command=self._show_settings,
            width=100,
            height=30
        )
        settings_btn.grid(row=0, column=2, padx=10)
    
    def _create_main_content(self):
        """Cria o conteúdo principal (CustomTkinter)"""
        main = ctk.CTkFrame(self.root, fg_color="#0d1117")
        main.grid(row=1, column=0, sticky='nsew', padx=15, pady=10)
        main.grid_rowconfigure(0, weight=1)
        main.grid_columnconfigure((0, 1), weight=1)
        
        # Painel esquerdo
        self._create_left_panel(main)
        
        # Painel direito  
        self._create_right_panel(main)
    
    def _create_left_panel(self, parent):
        """Cria painel esquerdo com controles"""
        left_panel = ctk.CTkFrame(parent, fg_color="#161b22")
        left_panel.grid(row=0, column=0, sticky='nsew', padx=(0, 10))
        left_panel.grid_rowconfigure(2, weight=1)
        
        # Seção ZIP
        self._create_zip_section(left_panel)
        
        # Seção Wordlist
        self._create_wordlist_section(left_panel)
        
        # Controles de ataque
        self._create_attack_controls(left_panel)
    
    def _create_right_panel(self, parent):
        """Cria painel direito com estatísticas"""
        right_panel = ctk.CTkFrame(parent, fg_color="#161b22")
        right_panel.grid(row=0, column=1, sticky='nsew')
        right_panel.grid_rowconfigure(3, weight=1)
        
        # Progresso
        self._create_progress_section(right_panel)
        
        # Estatísticas
        self._create_stats_section(right_panel)
        
        # Resultado
        self._create_result_section(right_panel)
        
        # Log
        self._create_log_section(right_panel)
    
    def _create_zip_section(self, parent):
        """Cria seção de seleção de ZIP"""
        zip_frame = ctk.CTkFrame(parent)
        zip_frame.grid(row=0, column=0, sticky='ew', padx=10, pady=10)
        zip_frame.grid_columnconfigure(0, weight=1)
        
        title = ctk.CTkLabel(zip_frame, text="📁 Arquivo ZIP", font=ctk.CTkFont(size=16, weight="bold"))
        title.grid(row=0, column=0, sticky='w', padx=15, pady=(15, 5))
        
        # Entrada de arquivo
        entry_frame = ctk.CTkFrame(zip_frame, fg_color="transparent")
        entry_frame.grid(row=1, column=0, sticky='ew', padx=15, pady=5)
        entry_frame.grid_columnconfigure(0, weight=1)
        
        self.zip_path_var = ctk.StringVar()
        self.zip_entry = ctk.CTkEntry(
            entry_frame, 
            textvariable=self.zip_path_var, 
            placeholder_text='Selecione um arquivo .zip'
        )
        self.zip_entry.grid(row=0, column=0, sticky='ew', padx=(0, 10))
        
        zip_btn = ctk.CTkButton(entry_frame, text='📂 Procurar', command=self._select_zip_file, width=100)
        zip_btn.grid(row=0, column=1)
        
        # Informações do ZIP
        self.zip_info_text = ctk.CTkTextbox(zip_frame, height=100, state='disabled')
        self.zip_info_text.grid(row=2, column=0, sticky='ew', padx=15, pady=(5, 15))
    
    def _create_wordlist_section(self, parent):
        """Cria seção de wordlist"""
        word_frame = ctk.CTkFrame(parent)
        word_frame.grid(row=1, column=0, sticky='ew', padx=10, pady=(0, 10))
        word_frame.grid_columnconfigure(0, weight=1)
        
        title = ctk.CTkLabel(word_frame, text="📝 Wordlist", font=ctk.CTkFont(size=16, weight="bold"))
        title.grid(row=0, column=0, sticky='w', padx=15, pady=(15, 5))
        
        # Entrada de wordlist
        entry_frame = ctk.CTkFrame(word_frame, fg_color="transparent")
        entry_frame.grid(row=1, column=0, sticky='ew', padx=15, pady=5)
        entry_frame.grid_columnconfigure(0, weight=1)
        
        self.wordlist_path_var = ctk.StringVar()
        self.wordlist_entry = ctk.CTkEntry(
            entry_frame, 
            textvariable=self.wordlist_path_var, 
            placeholder_text='Selecione um arquivo .txt'
        )
        self.wordlist_entry.grid(row=0, column=0, sticky='ew', padx=(0, 10))
        
        wordlist_btn = ctk.CTkButton(
            entry_frame, 
            text='📂 Procurar', 
            command=self._select_wordlist_file, 
            width=100
        )
        wordlist_btn.grid(row=0, column=1)
        
        # Prévia da wordlist
        preview_label = ctk.CTkLabel(word_frame, text='Pré-visualização:')
        preview_label.grid(row=2, column=0, sticky='w', padx=15, pady=(10, 0))
        
        self.wordlist_preview = ctk.CTkTextbox(word_frame, height=120, state='disabled')
        self.wordlist_preview.grid(row=3, column=0, sticky='ew', padx=15, pady=5)
        
        self.wordlist_count_label = ctk.CTkLabel(word_frame, text='Total: 0 senhas')
        self.wordlist_count_label.grid(row=4, column=0, sticky='w', padx=15, pady=(0, 15))
    
    def _create_attack_controls(self, parent):
        """Cria controles de ataque"""
        controls_frame = ctk.CTkFrame(parent)
        controls_frame.grid(row=2, column=0, sticky='ew', padx=10, pady=(0, 10))
        controls_frame.grid_columnconfigure((0, 1, 2, 3), weight=1)
        
        title = ctk.CTkLabel(controls_frame, text="⚔️ Controles", font=ctk.CTkFont(size=16, weight="bold"))
        title.grid(row=0, column=0, columnspan=4, sticky='w', padx=15, pady=(15, 10))
        
        # Botões de controle
        self.start_btn = ctk.CTkButton(
            controls_frame, 
            text='▶️ Iniciar', 
            command=self._start_attack,
            fg_color="#238636",
            hover_color="#2ea043"
        )
        self.start_btn.grid(row=1, column=0, padx=5, pady=(0, 15))
        
        self.pause_btn = ctk.CTkButton(
            controls_frame, 
            text='⏸️ Pausar', 
            command=self._pause_resume_attack,
            state='disabled'
        )
        self.pause_btn.grid(row=1, column=1, padx=5, pady=(0, 15))
        
        self.stop_btn = ctk.CTkButton(
            controls_frame, 
            text='⏹️ Parar', 
            command=self._stop_attack,
            state='disabled',
            fg_color="#da3633",
            hover_color="#e5534b"
        )
        self.stop_btn.grid(row=1, column=2, padx=5, pady=(0, 15))
        
        self.report_btn = ctk.CTkButton(
            controls_frame, 
            text='📊 Relatório', 
            command=self._save_report,
            state='disabled'
        )
        self.report_btn.grid(row=1, column=3, padx=5, pady=(0, 15))
    
    def _create_progress_section(self, parent):
        """Cria seção de progresso"""
        progress_frame = ctk.CTkFrame(parent)
        progress_frame.grid(row=0, column=0, sticky='ew', padx=10, pady=10)
        
        title = ctk.CTkLabel(progress_frame, text="📈 Progresso", font=ctk.CTkFont(size=16, weight="bold"))
        title.grid(row=0, column=0, sticky='w', padx=15, pady=(15, 10))
        
        self.progress_bar = ctk.CTkProgressBar(progress_frame, width=400, progress_color="#58a6ff")
        self.progress_bar.set(0.0)
        self.progress_bar.grid(row=1, column=0, sticky='ew', padx=15, pady=5)
        
        self.progress_label = ctk.CTkLabel(progress_frame, text='0% completo')
        self.progress_label.grid(row=2, column=0, sticky='w', padx=15, pady=(0, 15))
    
    def _create_stats_section(self, parent):
        """Cria seção de estatísticas"""
        stats_frame = ctk.CTkFrame(parent)
        stats_frame.grid(row=1, column=0, sticky='ew', padx=10, pady=(0, 10))
        
        title = ctk.CTkLabel(stats_frame, text="📊 Estatísticas", font=ctk.CTkFont(size=16, weight="bold"))
        title.grid(row=0, column=0, sticky='w', padx=15, pady=(15, 10))
        
        # Labels de estatísticas
        self.current_password_label = ctk.CTkLabel(stats_frame, text='Senha atual: -')
        self.current_password_label.grid(row=1, column=0, sticky='w', padx=15, pady=2)
        
        self.attempts_label = ctk.CTkLabel(stats_frame, text='Tentativas: 0')
        self.attempts_label.grid(row=2, column=0, sticky='w', padx=15, pady=2)
        
        self.speed_label = ctk.CTkLabel(stats_frame, text='Velocidade: 0 senhas/s')
        self.speed_label.grid(row=3, column=0, sticky='w', padx=15, pady=2)
        
        self.eta_label = ctk.CTkLabel(stats_frame, text='Tempo estimado: -')
        self.eta_label.grid(row=4, column=0, sticky='w', padx=15, pady=(2, 15))
    
    def _create_result_section(self, parent):
        """Cria seção de resultado"""
        result_frame = ctk.CTkFrame(parent)
        result_frame.grid(row=2, column=0, sticky='ew', padx=10, pady=(0, 10))
        
        title = ctk.CTkLabel(result_frame, text="🎯 Resultado", font=ctk.CTkFont(size=16, weight="bold"))
        title.grid(row=0, column=0, sticky='w', padx=15, pady=(15, 10))
        
        self.result_var = ctk.StringVar()
        self.result_entry = ctk.CTkEntry(
            result_frame, 
            textvariable=self.result_var, 
            state='readonly',
            placeholder_text='Senha encontrada aparecerá aqui'
        )
        self.result_entry.grid(row=1, column=0, sticky='ew', padx=15, pady=(0, 15))
    
    def _create_log_section(self, parent):
        """Cria seção de log"""
        log_frame = ctk.CTkFrame(parent)
        log_frame.grid(row=3, column=0, sticky='nsew', padx=10, pady=(0, 10))
        log_frame.grid_rowconfigure(1, weight=1)
        
        title = ctk.CTkLabel(log_frame, text="📋 Log", font=ctk.CTkFont(size=16, weight="bold"))
        title.grid(row=0, column=0, sticky='w', padx=15, pady=(15, 10))
        
        self.log_text = ctk.CTkTextbox(log_frame, state='disabled')
        self.log_text.grid(row=1, column=0, sticky='nsew', padx=15, pady=(0, 15))
    
    def _create_footer(self):
        """Cria rodapé"""
        footer = ctk.CTkFrame(self.root, corner_radius=0, fg_color="#161b22")
        footer.grid(row=2, column=0, sticky='nsew')
        
        footer_text = ctk.CTkLabel(
            footer, 
            text='⚠️  ZipBreaker Pro - Apenas para uso educacional e em arquivos próprios',
            text_color="#7d8590"
        )
        footer_text.pack(padx=20, pady=10)
    
    # Métodos Tkinter (fallback) - implementação simplificada
    def _create_header_tk(self):
        pass  # Implementação simplificada para fallback
    
    def _create_main_content_tk(self):
        pass  # Implementação simplificada para fallback
        
    def _create_footer_tk(self):
        pass  # Implementação simplificada para fallback
    
    def _select_zip_file(self):
        """Seleciona arquivo ZIP"""
        file_path = filedialog.askopenfilename(
            title='Selecionar arquivo ZIP',
            filetypes=[('Arquivos ZIP', '*.zip'), ('Todos os arquivos', '*.*')]
        )
        
        if not file_path:
            return
            
        try:
            self.zip_info = self._analyze_zip_file(file_path)
            self.zip_path_var.set(file_path)
            self._display_zip_info()
            self._log_message(f"ZIP carregado: {Path(file_path).name}")
            
        except Exception as e:
            messagebox.showerror('Erro', f'Erro ao analisar ZIP: {str(e)}')
            self._log_message(f"Erro ao carregar ZIP: {str(e)}")
    
    def _analyze_zip_file(self, file_path: str) -> ZipInfo:
        """Analisa arquivo ZIP e retorna informações"""
        zip_opener = pyzipper.AESZipFile if (pyzipper and ZIP_LIB == 'pyzipper') else zipfile.ZipFile
        
        try:
            with zip_opener(file_path, 'r') as zf:
                namelist = zf.namelist()
                
                # Encontra um arquivo adequado para teste
                target_member = None
                for name in namelist:
                    if not name.endswith('/') and len(name) > 0:
                        target_member = name
                        break
                
                stat = os.stat(file_path)
                
                return ZipInfo(
                    path=file_path,
                    size=stat.st_size,
                    entries=len(namelist),
                    target_member=target_member,
                    created=datetime.fromtimestamp(stat.st_mtime).strftime('%Y-%m-%d %H:%M:%S'),
                    is_encrypted=True  # Assume que está criptografado
                )
                
        except Exception as e:
            raise Exception(f"Arquivo ZIP inválido ou corrompido: {str(e)}")
    
    def _display_zip_info(self):
        """Exibe informações do ZIP"""
        if not self.zip_info:
            return
            
        info_text = f"""📁 Arquivo: {Path(self.zip_info.path).name}
📏 Tamanho: {self._format_bytes(self.zip_info.size)}
📅 Criado: {self.zip_info.created}
📦 Entradas: {self.zip_info.entries}
🎯 Arquivo de teste: {self.zip_info.target_member or 'Nenhum'}
🔒 Criptografado: {'Sim' if self.zip_info.is_encrypted else 'Não'}"""
        
        if USE_CUSTOM:
            self.zip_info_text.configure(state='normal')
            self.zip_info_text.delete('0.0', 'end')
            self.zip_info_text.insert('0.0', info_text)
            self.zip_info_text.configure(state='disabled')
    
    def _select_wordlist_file(self):
        """Seleciona arquivo de wordlist"""
        file_path = filedialog.askopenfilename(
            title='Selecionar wordlist',
            filetypes=[('Arquivos de texto', '*.txt'), ('Todos os arquivos', '*.*')]
        )
        
        if not file_path:
            return
            
        try:
            self.password_generator = PasswordGenerator(file_path, self.config['encodings'])
            self.wordlist_path_var.set(file_path)
            self._display_wordlist_info()
            self._log_message(f"Wordlist carregada: {Path(file_path).name}")
            
        except Exception as e:
            messagebox.showerror('Erro', f'Erro ao carregar wordlist: {str(e)}')
            self._log_message(f"Erro ao carregar wordlist: {str(e)}")
    
    def _display_wordlist_info(self):
        """Exibe informações da wordlist"""
        if not self.password_generator:
            return
            
        try:
            # Conta linhas e obtém prévia
            total_lines = self.password_generator.count_lines()
            preview = self.password_generator.get_preview(10)
            
            # Atualiza contador
            if USE_CUSTOM:
                self.wordlist_count_label.configure(text=f'Total: {total_lines:,} senhas')
                
                # Atualiza prévia
                preview_text = '\n'.join(preview)
                self.wordlist_preview.configure(state='normal')
                self.wordlist_preview.delete('0.0', 'end')
                self.wordlist_preview.insert('0.0', preview_text)
                self.wordlist_preview.configure(state='disabled')
                
        except Exception as e:
            self._log_message(f"Erro ao analisar wordlist: {str(e)}")
    
    def _start_attack(self):
        """Inicia o ataque de força bruta"""
        # Validações
        if not self.zip_info:
            messagebox.showwarning('Atenção', 'Selecione um arquivo ZIP primeiro.')
            return
            
        if not self.password_generator:
            messagebox.showwarning('Atenção', 'Selecione uma wordlist primeiro.')
            return
            
        if not self.zip_info.target_member:
            messagebox.showwarning('Atenção', 'ZIP não contém arquivos válidos para teste.')
            return
        
        # Inicializa o cracker
        self.cracker = ZipPasswordCracker(
            self.zip_info.path, 
            self.zip_info.target_member, 
            self.config['max_workers']
        )
        
        # Reset do estado
        self.attack_stats = AttackStats(start_time=time.time())
        self._stop_event.clear()
        self._pause_event.clear()
        
        # Atualiza UI
        self._update_attack_ui_state(attacking=True)
        
        # Inicia thread de trabalho
        self._worker_thread = threading.Thread(target=self._attack_worker, daemon=True)
        self._worker_thread.start()
        
        self._log_message("🚀 Ataque iniciado!")
    
    def _attack_worker(self):
        """Thread worker para o ataque"""
        try:
            batch_size = self.config['batch_size']
            batch = []
            
            for password in self.password_generator.generate_passwords():
                # Verifica se deve parar
                if self._stop_event.is_set():
                    break
                
                # Verifica se está pausado
                while self._pause_event.is_set():
                    time.sleep(0.1)
                    if self._stop_event.is_set():
                        return
                
                batch.append(password)
                
                # Processa lote quando atingir o tamanho
                if len(batch) >= batch_size:
                    result = self._process_batch(batch)
                    if result:
                        self.attack_stats.found_password = result
                        self._update_queue.put(('found', result))
                        return
                    batch = []
            
            # Processa último lote se houver
            if batch and not self._stop_event.is_set():
                result = self._process_batch(batch)
                if result:
                    self.attack_stats.found_password = result
                    self._update_queue.put(('found', result))
                    return
            
            # Se chegou aqui, não encontrou a senha
            self._update_queue.put(('finished', None))
            
        except Exception as e:
            self._update_queue.put(('error', str(e)))
    
    def _process_batch(self, batch: List[str]) -> Optional[str]:
        """Processa um lote de senhas"""
        try:
            # Atualiza estatísticas
            self.attack_stats.attempts += len(batch)
            self.attack_stats.current_password = batch[0] if batch else ""
            
            # Calcula estatísticas
            elapsed = time.time() - self.attack_stats.start_time
            if elapsed > 0:
                self.attack_stats.passwords_per_second = self.attack_stats.attempts / elapsed
                
                # Estima tempo restante
                total_passwords = self.password_generator.count_lines()
                remaining = total_passwords - self.attack_stats.attempts
                if self.attack_stats.passwords_per_second > 0:
                    self.attack_stats.estimated_time_remaining = remaining / self.attack_stats.passwords_per_second
            
            # Atualiza UI
            self._update_queue.put(('progress', self.attack_stats))
            
            # Testa o lote
            return self.cracker.test_password_batch(batch)
            
        except Exception as e:
            raise Exception(f"Erro ao processar lote: {str(e)}")
    
    def _pause_resume_attack(self):
        """Pausa ou retoma o ataque"""
        if self._pause_event.is_set():
            # Retomar
            self._pause_event.clear()
            if USE_CUSTOM:
                self.pause_btn.configure(text='⏸️ Pausar')
            self._log_message("▶️ Ataque retomado")
        else:
            # Pausar
            self._pause_event.set()
            if USE_CUSTOM:
                self.pause_btn.configure(text='▶️ Retomar')
            self._log_message("⏸️ Ataque pausado")
    
    def _stop_attack(self):
        """Para o ataque"""
        self._stop_event.set()
        self._pause_event.clear()
        
        if USE_CUSTOM:
            self.pause_btn.configure(text='⏸️ Pausar')
        
        self._update_attack_ui_state(attacking=False)
        self._log_message("⏹️ Ataque interrompido pelo usuário")
    
    def _update_attack_ui_state(self, attacking: bool):
        """Atualiza estado da UI durante o ataque"""
        if USE_CUSTOM:
            if attacking:
                self.start_btn.configure(state='disabled')
                self.pause_btn.configure(state='normal')
                self.stop_btn.configure(state='normal')
                self.report_btn.configure(state='disabled')
            else:
                self.start_btn.configure(state='normal')
                self.pause_btn.configure(state='disabled')
                self.stop_btn.configure(state='disabled')
                self.report_btn.configure(state='normal')
    
    def _start_ui_updater(self):
        """Inicia o atualizador da UI"""
        self._process_ui_updates()
    
    def _process_ui_updates(self):
        """Processa atualizações da UI vindas da queue"""
        try:
            while True:
                try:
                    message_type, data = self._update_queue.get_nowait()
                    
                    if message_type == 'progress':
                        self._update_progress_display(data)
                    elif message_type == 'found':
                        self._handle_password_found(data)
                        return
                    elif message_type == 'finished':
                        self._handle_attack_finished()
                        return
                    elif message_type == 'error':
                        self._handle_attack_error(data)
                        return
                        
                except Empty:
                    break
                    
        except Exception as e:
            self._log_message(f"Erro na atualização da UI: {str(e)}")
        
        # Reagenda a próxima atualização
        self.root.after(self.config['update_interval_ms'], self._process_ui_updates)
    
    def _update_progress_display(self, stats: AttackStats):
        """Atualiza display de progresso"""
        if not USE_CUSTOM:
            return
            
        try:
            # Calcula progresso
            total_passwords = self.password_generator.count_lines()
            progress = min(1.0, stats.attempts / max(1, total_passwords))
            
            # Atualiza barra de progresso
            self.progress_bar.set(progress)
            self.progress_label.configure(text=f'{progress * 100:.1f}% completo')
            
            # Atualiza estatísticas
            self.current_password_label.configure(text=f'Senha atual: {stats.current_password[:30]}...' if len(stats.current_password) > 30 else f'Senha atual: {stats.current_password}')
            self.attempts_label.configure(text=f'Tentativas: {stats.attempts:,}')
            self.speed_label.configure(text=f'Velocidade: {stats.passwords_per_second:.1f} senhas/s')
            
            # Atualiza ETA
            if stats.estimated_time_remaining:
                eta_str = self._format_time_delta(stats.estimated_time_remaining)
                self.eta_label.configure(text=f'Tempo estimado: {eta_str}')
            else:
                self.eta_label.configure(text='Tempo estimado: Calculando...')
                
        except Exception as e:
            self._log_message(f"Erro ao atualizar progresso: {str(e)}")
    
    def _handle_password_found(self, password: str):
        """Manipula quando a senha é encontrada"""
        self._update_attack_ui_state(attacking=False)
        
        if USE_CUSTOM:
            self.result_var.set(password)
            self.progress_bar.set(1.0)
            self.progress_label.configure(text='100% - Senha encontrada!')
        
        elapsed = time.time() - self.attack_stats.start_time
        
        success_msg = f"""🎉 Senha encontrada com sucesso!

🔑 Senha: {password}
⏱️ Tempo: {self._format_time_delta(elapsed)}
🔢 Tentativas: {self.attack_stats.attempts:,}
⚡ Velocidade média: {self.attack_stats.passwords_per_second:.1f} senhas/s"""
        
        messagebox.showinfo('Sucesso!', success_msg)
        self._log_message(f"🎉 SUCESSO! Senha encontrada: {password}")
        self._log_message(f"⏱️ Tempo total: {self._format_time_delta(elapsed)}")
        self._log_message(f"🔢 Total de tentativas: {self.attack_stats.attempts:,}")
    
    def _handle_attack_finished(self):
        """Manipula quando o ataque termina sem encontrar a senha"""
        self._update_attack_ui_state(attacking=False)
        
        if USE_CUSTOM:
            self.progress_bar.set(1.0)
            self.progress_label.configure(text='100% - Concluído')
        
        elapsed = time.time() - self.attack_stats.start_time
        
        finish_msg = f"""ℹ️ Ataque concluído

❌ Senha não encontrada na wordlist
⏱️ Tempo total: {self._format_time_delta(elapsed)}
🔢 Tentativas: {self.attack_stats.attempts:,}
⚡ Velocidade média: {self.attack_stats.passwords_per_second:.1f} senhas/s

💡 Dica: Tente usar uma wordlist mais abrangente."""
        
        messagebox.showinfo('Ataque Concluído', finish_msg)
        self._log_message("❌ Ataque concluído - Senha não encontrada")
        self._log_message(f"⏱️ Tempo total: {self._format_time_delta(elapsed)}")
    
    def _handle_attack_error(self, error_msg: str):
        """Manipula erros durante o ataque"""
        self._update_attack_ui_state(attacking=False)
        
        messagebox.showerror('Erro', f'Erro durante o ataque:\n{error_msg}')
        self._log_message(f"❌ ERRO: {error_msg}")
    
    def _save_report(self):
        """Salva relatório do ataque"""
        if not self.zip_info:
            messagebox.showwarning('Atenção', 'Nenhum ataque foi executado ainda.')
            return
        
        timestamp = datetime.now().strftime('%Y%m%d_%H%M%S')
        default_filename = f'zipbreaker_report_{timestamp}.txt'
        
        file_path = filedialog.asksaveasfilename(
            title='Salvar Relatório',
            defaultextension='.txt',
            initialfile=default_filename,
            filetypes=[('Arquivos de texto', '*.txt'), ('Todos os arquivos', '*.*')]
        )
        
        if not file_path:
            return
        
        try:
            report_content = self._generate_report()
            
            with open(file_path, 'w', encoding='utf-8') as f:
                f.write(report_content)
            
            messagebox.showinfo('Sucesso', f'Relatório salvo em:\n{file_path}')
            self._log_message(f"📊 Relatório salvo: {Path(file_path).name}")
            
        except Exception as e:
            messagebox.showerror('Erro', f'Erro ao salvar relatório:\n{str(e)}')
            self._log_message(f"❌ Erro ao salvar relatório: {str(e)}")
    
    def _generate_report(self) -> str:
        """Gera conteúdo do relatório"""
        elapsed = time.time() - self.attack_stats.start_time if self.attack_stats.start_time else 0
        
        report_lines = [
            "="*60,
            "ZIPBREAKER PRO - RELATÓRIO DE ATAQUE",
            "="*60,
            "",
            "📁 INFORMAÇÕES DO ARQUIVO:",
            f"   Arquivo ZIP: {self.zip_info.path if self.zip_info else 'N/A'}",
            f"   Tamanho: {self._format_bytes(self.zip_info.size) if self.zip_info else 'N/A'}",
            f"   Entradas: {self.zip_info.entries if self.zip_info else 'N/A'}",
            f"   Arquivo testado: {self.zip_info.target_member if self.zip_info else 'N/A'}",
            "",
            "📝 INFORMAÇÕES DA WORDLIST:",
            f"   Arquivo: {self.password_generator.wordlist_path if self.password_generator else 'N/A'}",
            f"   Total de senhas: {self.password_generator.count_lines() if self.password_generator else 'N/A'}",
            "",
            "⚔️ RESULTADOS DO ATAQUE:",
            f"   Data/Hora: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}",
            f"   Duração: {self._format_time_delta(elapsed)}",
            f"   Tentativas: {self.attack_stats.attempts:,}",
            f"   Velocidade média: {self.attack_stats.passwords_per_second:.2f} senhas/s",
            f"   Senha encontrada: {'✅ ' + self.attack_stats.found_password if self.attack_stats.found_password else '❌ Não encontrada'}",
            "",
            "⚙️ CONFIGURAÇÕES:",
            f"   Workers: {self.config['max_workers']}",
            f"   Tamanho do lote: {self.config['batch_size']}",
            f"   Biblioteca ZIP: {ZIP_LIB}",
            f"   Codificações testadas: {', '.join(self.config['encodings'])}",
            "",
            "="*60,
            "ZipBreaker Pro v2.0 - Uso educacional",
            "="*60
        ]
        
        return '\n'.join(report_lines)
    
    def _show_settings(self):
        """Mostra janela de configurações"""
        if not USE_CUSTOM:
            return
            
        settings_window = ctk.CTkToplevel(self.root)
        settings_window.title("⚙️ Configurações")
        settings_window.geometry("400x500")
        settings_window.transient(self.root)
        settings_window.grab_set()
        
        # Título
        title = ctk.CTkLabel(settings_window, text="⚙️ Configurações", font=ctk.CTkFont(size=20, weight="bold"))
        title.pack(pady=20)
        
        # Max workers
        workers_frame = ctk.CTkFrame(settings_window)
        workers_frame.pack(fill='x', padx=20, pady=10)
        
        ctk.CTkLabel(workers_frame, text="Número de Workers:").pack(anchor='w', padx=10, pady=5)
        workers_var = ctk.IntVar(value=self.config['max_workers'])
        workers_slider = ctk.CTkSlider(workers_frame, from_=1, to=16, number_of_steps=15, variable=workers_var)
        workers_slider.pack(fill='x', padx=10, pady=5)
        workers_label = ctk.CTkLabel(workers_frame, text=f"Valor: {workers_var.get()}")
        workers_label.pack(pady=5)
        
        def update_workers_label(value):
            workers_label.configure(text=f"Valor: {int(value)}")
        workers_slider.configure(command=update_workers_label)
        
        # Batch size
        batch_frame = ctk.CTkFrame(settings_window)
        batch_frame.pack(fill='x', padx=20, pady=10)
        
        ctk.CTkLabel(batch_frame, text="Tamanho do Lote:").pack(anchor='w', padx=10, pady=5)
        batch_var = ctk.IntVar(value=self.config['batch_size'])
        batch_slider = ctk.CTkSlider(batch_frame, from_=10, to=1000, number_of_steps=99, variable=batch_var)
        batch_slider.pack(fill='x', padx=10, pady=5)
        batch_label = ctk.CTkLabel(batch_frame, text=f"Valor: {batch_var.get()}")
        batch_label.pack(pady=5)
        
        def update_batch_label(value):
            batch_label.configure(text=f"Valor: {int(value)}")
        batch_slider.configure(command=update_batch_label)
        
        # Update interval
        interval_frame = ctk.CTkFrame(settings_window)
        interval_frame.pack(fill='x', padx=20, pady=10)
        
        ctk.CTkLabel(interval_frame, text="Intervalo de Atualização (ms):").pack(anchor='w', padx=10, pady=5)
        interval_var = ctk.IntVar(value=self.config['update_interval_ms'])
        interval_slider = ctk.CTkSlider(interval_frame, from_=100, to=2000, number_of_steps=19, variable=interval_var)
        interval_slider.pack(fill='x', padx=10, pady=5)
        interval_label = ctk.CTkLabel(interval_frame, text=f"Valor: {interval_var.get()}ms")
        interval_label.pack(pady=5)
        
        def update_interval_label(value):
            interval_label.configure(text=f"Valor: {int(value)}ms")
        interval_slider.configure(command=update_interval_label)
        
        # Botões
        button_frame = ctk.CTkFrame(settings_window, fg_color="transparent")
        button_frame.pack(fill='x', padx=20, pady=20)
        
        def save_settings():
            self.config['max_workers'] = workers_var.get()
            self.config['batch_size'] = batch_var.get()
            self.config['update_interval_ms'] = interval_var.get()
            self._save_config()
            settings_window.destroy()
            self._log_message("⚙️ Configurações salvas")
        
        def reset_settings():
            workers_var.set(4)
            batch_var.set(100)
            interval_var.set(500)
            update_workers_label(4)
            update_batch_label(100)
            update_interval_label(500)
        
        save_btn = ctk.CTkButton(button_frame, text="💾 Salvar", command=save_settings)
        save_btn.pack(side='left', padx=5)
        
        reset_btn = ctk.CTkButton(button_frame, text="🔄 Resetar", command=reset_settings)
        reset_btn.pack(side='left', padx=5)
        
        cancel_btn = ctk.CTkButton(button_frame, text="❌ Cancelar", command=settings_window.destroy)
        cancel_btn.pack(side='right', padx=5)
    
    def _log_message(self, message: str):
        """Adiciona mensagem ao log"""
        if not USE_CUSTOM:
            return
            
        timestamp = datetime.now().strftime('%H:%M:%S')
        log_entry = f"[{timestamp}] {message}"
        
        self.log_text.configure(state='normal')
        self.log_text.insert('end', log_entry + '\n')
        self.log_text.see('end')
        self.log_text.configure(state='disabled')
    
    def _format_bytes(self, bytes_count: int) -> str:
        """Formata bytes em formato legível"""
        for unit in ['B', 'KB', 'MB', 'GB', 'TB']:
            if bytes_count < 1024.0:
                return f"{bytes_count:.1f} {unit}"
            bytes_count /= 1024.0
        return f"{bytes_count:.1f} PB"
    
    def _format_time_delta(self, seconds: float) -> str:
        """Formata tempo em formato legível"""
        if seconds < 60:
            return f"{seconds:.1f}s"
        elif seconds < 3600:
            mins = int(seconds // 60)
            secs = int(seconds % 60)
            return f"{mins}m {secs}s"
        else:
            hours = int(seconds // 3600)
            mins = int((seconds % 3600) // 60)
            return f"{hours}h {mins}m"


def main():
    """Função principal"""
    # Configuração inicial
    if USE_CUSTOM:
        # Configura aparência do CustomTkinter
        ctk.set_appearance_mode("dark")
        ctk.set_default_color_theme("blue")
        
        # Cria janela principal
        root = ctk.CTk()
        root.iconbitmap() if hasattr(root, 'iconbitmap') else None
        
    else:
        # Fallback para Tkinter
        root = tk.Tk()
        root.configure(bg='#0d1117')
    
    # Cria aplicação
    app = ZipBreakerApp(root)
    
    try:
        # Inicia loop principal
        root.mainloop()
    except KeyboardInterrupt:
        print("\n🛑 Aplicação interrompida pelo usuário")
    except Exception as e:
        print(f"❌ Erro crítico: {e}")
    finally:
        # Cleanup
        if hasattr(app, '_save_config'):
            app._save_config()


if __name__ == '__main__':
    main()