(* SBC7_12368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_12368_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_0LE0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_0RE0RA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12368_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_1RB0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_1LB0RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12368_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_1RB0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_1LB0RA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12368_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_1RB0LE_1LC1LF_0RA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_1LB0RE_1RC1RF_0LA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12368_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_1RB0LE_1LC1LF_0RA---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_1LB0RE_1RC1RF_0LA---_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12368_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_1RB0LE_1LC1LF_1LA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_1LB0RE_1RC1RF_1RA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12368_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LA0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12368_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_1RB0LE_1LC1RF_1LA0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_1RA0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12368_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_1RB0LE_1LC1RF_1LF0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_1RF0LA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12368_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1LC_1RB0LF_1RA0RC_0LC1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1RC_1LB0RF_1LA0LC_0RC1RB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12368_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1RC_1RF0LE_0RF0RC_0LC0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12368_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LE0LD_0LC0LG_0RF0LA_1RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RE0RD_0RC0RG_0LF0RA_1LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12368_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LE0LD_0LC0RA_0RF0LA_1RB1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RE0RD_0RC0LA_0LF0RA_1LB1RA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12368_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12368_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LE0LD_0LC0RF_0RF0LA_1RB1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RE0RD_0RC0LF_0LF0RA_1LB1RA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
