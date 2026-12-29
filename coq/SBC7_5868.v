(* SBC7_5868.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5868) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5868_00 : ~halts (TM_from_str "1RB0RE_0RC1LD_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5868_01 : ~halts (TM_from_str "1RB0RE_0RC1LD_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5868_02 : ~halts (TM_from_str "1RB0RE_0RC1LD_0LD---_1RE0LE_0RF0LC_1LC1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5868_03 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA---_0RF0LE_0LG0RD_1RA0LC_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5868_04 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA---_1RF0LE_1LD0RF_0RG0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5868_05 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_5868_06 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RF_0LE0RB_1RE1LC_0RG0RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;0;1] [1;0;1;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5868_07 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RF_1RB0LE_1RE1LC_0RG0RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5868_08 : ~halts (TM_from_str "1RB0RE_0RC1LD_1RD1RA_1LB1LE_0LF0LF_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RD_1LD1LA_1RB1RE_0RF0RF_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;1;0;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5868_09 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5868_10 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5868_11 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5868_12 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD---_1RE0LE_0RF0LC_1LC1RG_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5868_13 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD---_1RE0LE_0RF0LC_1LC1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5868_14 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD0LG_1RA---_1LF0RC_0LB1RC_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD0RG_1LA---_1RF0LC_0RB1LC_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
