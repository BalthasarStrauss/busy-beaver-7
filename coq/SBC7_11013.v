(* SBC7_11013.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11013) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11013_00 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE1LG_1RG0LF_1LD---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11013_01 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE1RG_0RG0LF_1LD---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11013_02 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE1RG_1LG0LF_1LD---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11013_03 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE1RG_1RC0LF_1LD---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11013_04 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE1RG_1RF0LC_0LD---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11013_05 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE1RG_1RF0LC_1LD---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11013_06 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE1RG_1RF0LF_1LD---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11013_07 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE1RG_1RG0LF_1LD---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01001 *)
Lemma sbc7_11013_08 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RE_0LA0LC_1RB1RA_0RD0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=001 *)
Lemma sbc7_11013_09 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RE_0LA0LC_1RB1RE_0RD0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11013_10 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RE_0LA0RE_1LA0LC_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11013_11 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1LE_1LA0LG_1LB0LC_1LC1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1RE_1RA0RG_1RB0RC_1RC1LB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11013_12 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1LE_1LA1LG_1LB0LC_1LC1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1RE_1RA1RG_1RB0RC_1RC1LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11013_13 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1RA_0LA0RE_---0LC_0LF0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11013_14 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1RA_0LA0RE_0LF0LC_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
