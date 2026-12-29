(* SBC7_3443.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3443) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3443_00 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD0LA_1LE0RC_1RC0LF_1LB1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD0RA_1RE0LC_1LC0RF_1RB1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3443_01 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD0RB_1LE1RA_0RG0LF_0LA0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3443_02 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD0RB_1LE1RA_0RG0LF_0LA0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3443_03 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD0RB_1LE1RA_1RG0LF_0LA0LB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3443_04 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD0RG_1LB---_1LF1LG_0LA1LF_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD0LG_1RB---_1RF1RG_0RA1RF_0LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3443_05 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RA_0LA0RE_0RF0RG_1LD---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3443_06 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RA_0LA0RE_0RF0RG_1LD---_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3443_07 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RA_0LA1LA_0RF0RG_1LD---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3443_08 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RA_0LA1LD_0RF0RG_1LD---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3443_09 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RA_0LA1RE_0RF0RG_1LD---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3443_10 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RA_0LA1RE_0RF0RG_1LD---_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3443_11 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RA_1RE0LA_1RF0RG_1LD---_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3443_12 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RA_1RE0LA_1RF0RG_1LD---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3443_13 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LC---_0RF1LG_1LG1RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3443_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD1RE_1LA0RB_0RF1RG_1LG1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
