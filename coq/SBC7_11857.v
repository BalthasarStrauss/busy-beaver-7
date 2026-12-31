(* SBC7_11857.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11857) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11857_00 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RA_1LA1LE_1RC0RF_---0LC_0LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11857_01 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RA_1LA1LE_1RC0RF_---0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11857_02 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RA_1RD1RA_0LF0LC_0RE1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11857_03 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RE_1RA0LE_1RB0LF_1LD1LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11857_04 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RF_1LA1LE_---0RF_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11857_05 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RF_1RD1RA_0LF0LG_1LF0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11857_06 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1LA_1LA1LE_---0RF_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11857_07 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RE_1RG0LC_0RF---_0RG1LC_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_11857_08 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RF_1LF1LE_1RA0LC_0RA0LF_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11857_09 : ~halts (TM_from_str "1RB1RF_0LB0LC_0LD1LC_1RE1RA_1RA---_0RD0RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11857_10 : ~halts (TM_from_str "1RB1RF_0LB0LC_0LD1LC_1RE1RF_1RA---_1RB0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11857_11 : ~halts (TM_from_str "1RB1RF_0LB0LC_1LD0RD_0RE0LF_1RC1LE_1LG---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB0RC_1RD0LD_0LE0RF_1LC1RE_1RG---_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11857_12 : ~halts (TM_from_str "1RB1RF_0LB0LC_1LD0RD_0RE0LF_1RC1LE_1LG---_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB0RC_1RD0LD_0LE0RF_1LC1RE_1RG---_1LG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11857_13 : ~halts (TM_from_str "1RB1RF_0LB0LC_1RD1LC_1RE1LB_1RB1RA_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11857_14 : ~halts (TM_from_str "1RB1RF_0LB0LC_1RD1LE_1RA---_0LC1LE_0RA0RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
