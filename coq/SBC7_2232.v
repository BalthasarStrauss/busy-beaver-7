(* SBC7_2232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2232_00 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LD_1RE1RB_1RF1LE_---1LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2232_01 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LD_1RE1RB_1RF1LE_---1RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_2232_02 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LF_1LE0RB_---1LF_0RF1LA_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_2232_03 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LF_1LE0RB_---1LF_1RB1LA_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2232_04 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LF_1LE1LF_1RD1LE_---1RB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2232_05 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LF_1RE1LF_1RD1LE_---1RB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_2232_06 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LG_0RE0RD_0RA1RF_1LC1LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2232_07 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0RF_1LE1RF_1RD1LE_0LB0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2232_08 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LA_1LE1RF_1RD1LE_0LB0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2232_09 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LA_1LE1RF_1RD1LE_1LB0RD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2232_10 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LA_1LE1RF_1RD1LE_1RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2232_11 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LA_1LE1RF_1RD1LE_1RA1LB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2232_12 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LA_1RE1LD_1RA1RF_1RE0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2232_13 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LB_1LE1RF_1RD1LE_1RA0RD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2232_14 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LC_1RE1LA_1RA1RF_1LB0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
