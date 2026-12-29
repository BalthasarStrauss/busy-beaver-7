(* SBC7_4888.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4888) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4888_00 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LC_0LE0LE_1RA1LC_1RD1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4888_01 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LC_1LF0RE_0LC0RE_1RA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RC_1RF0LE_0RC0LE_1LA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4888_02 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LD_1LG1RE_0RG0LF_---0RC_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4888_03 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1RA0LC_0RB1RC_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4888_04 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1RA0LC_1LD1LD_1RG---_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4888_05 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1RA0LE_1LD1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4888_06 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1RA0LE_1LD1RC_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4888_07 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1RA0LE_1LD1RE_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4888_08 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1RA0LE_1LD1RE_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4888_09 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LF_1RA1LE_0RE0LC_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_4888_10 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0RG_1RA0LE_1RD0LF_0LB1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4888_11 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1LD_1RA0LE_1LD1RC_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4888_12 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1LD_1RA0LE_1LD1RE_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4888_13 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1LD_1RA1LE_0RE0LC_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4888_14 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1LD_1RA1LE_1RE0LC_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
