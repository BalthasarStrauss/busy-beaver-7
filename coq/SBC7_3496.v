(* SBC7_3496.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3496) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3496_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RG_0LA---_1LA1LE_1RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_3496_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RG_1LA0LF_1LC1RA_0RE0LF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_3496_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RG_1LA0LF_1LC1RA_0RE1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_3496_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RG_1LA1LB_1LC1RA_0RE0LF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_3496_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RG_1LA1LC_1LC1RA_0RE---_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3496_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RG_1LA1RE_1LC1RA_0RE---_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3496_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD1RB_1LE0RF_0LF---_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_0LD1LB_1RE0LF_0RF---_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3496_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD1RB_1LE1RB_0LF---_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_0LD1LB_1RE1LB_0RF---_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3496_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LB1RD_0LA---_1LA1LB_1LE0RG_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3496_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LB1RD_0LA---_1LA1LB_1LF0RG_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3496_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0LE1LB_1LF1LA_1RD1RG_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3496_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0LE1RG_1LF1LA_1RD1RG_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3496_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RG_1LA1LE_1LE1RD_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3496_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RG_1LA1LE_1RG1RD_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3496_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA0RF_1LA1LE_1RA1RG_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
