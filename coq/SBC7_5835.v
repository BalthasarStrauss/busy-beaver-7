(* SBC7_5835.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5835) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5835_00 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LE_1RE1RF_1LC1RB_1RG---_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5835_01 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LF_0LA1LC_1RF---_1LG1RB_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5835_02 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LF_1LE0RB_0RD0LC_1LG---_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5835_03 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1LE_0LC---_1RF1RB_1RE0LG_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5835_04 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RC_1RE0LF_0LD1RB_---1LG_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5835_05 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RC_1RE0LG_0LF1RB_---0LG_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5835_06 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RC_1RE0LG_1LF1RB_---0LG_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5835_07 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RE_1RE---_1RF1RB_0LF0LG_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5835_08 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RG_1RE0LD_0LF1RB_0LC1LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5835_09 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RG_1RE0LE_0RF1LB_1LG0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5835_10 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RG_1RE0LE_0RF1LB_1LG1RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5835_11 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RG_1RE0LF_0LD1RB_0LC1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5835_12 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RG_1RE0LF_1LD1RB_0LC1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_5835_13 : ~halts (TM_from_str "1RB0RE_0RC0RB_0LD---_0LD1LE_1RF0LG_1RA0RF_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_5835_14 : ~halts (TM_from_str "1RB0RE_0RC0RB_0LD0LF_1LE0RG_1RA0LC_0RC0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.
