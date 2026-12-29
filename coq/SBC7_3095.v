(* SBC7_3095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3095_00 : ~halts (TM_from_str "1RB0LE_0LC0LG_0RF1RD_1RE---_0LA1LB_1LA0RC_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_0LF1LD_1LE---_0RA1RB_1RA0LC_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3095_01 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LA0RD_1RC1LB_1RF---_0LD0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RA0LD_1LC1RB_1LF---_0RD0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3095_02 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LE0RD_1RC0RD_1LD0LF_1LB1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RE0LD_1LC0LD_1RD0RF_1RB1LA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3095_03 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LE0RD_1RC1RB_1LD0LF_1LB1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RE0LD_1LC1LB_1RD0RF_1RB1LA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3095_04 : ~halts (TM_from_str "1RB0LE_0LC0LG_1RF0LD_0LE0RE_1RC1LB_1LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1LF0RD_0RE0LE_1LC1RB_1RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3095_05 : ~halts (TM_from_str "1RB0LE_0LC0LG_1RF0LD_0LE0RE_1RC1LB_1LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1LF0RD_0RE0LE_1LC1RB_1RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3095_06 : ~halts (TM_from_str "1RB0LE_0LC0LG_1RF0LD_0LE0RE_1RC1LB_1LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1LF0RD_0RE0LE_1LC1RB_1RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3095_07 : ~halts (TM_from_str "1RB0LE_0LC0LG_1RF0LD_0LE0RE_1RC1LB_1LA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1LF0RD_0RE0LE_1LC1RB_1RA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3095_08 : ~halts (TM_from_str "1RB0LE_0LC0LG_1RF1LD_1LE0RB_0LC1RG_0RD---_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1LF1RD_1RE0LB_0RC1LG_0LD---_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_3095_09 : ~halts (TM_from_str "1RB0LE_0LC0RA_---0RD_1RE0LG_1LF0RB_1LD1LE_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_---0LD_1LE0RG_1RF0LB_1RD1RE_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_3095_10 : ~halts (TM_from_str "1RB0LE_0LC0RA_---0RD_1RE0LG_1LF0RB_1LD1LE_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_---0LD_1LE0RG_1RF0LB_1RD1RE_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_3095_11 : ~halts (TM_from_str "1RB0LE_0LC0RA_---0RD_1RE0LG_1LF0RB_1LD1LE_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_---0LD_1LE0RG_1RF0LB_1RD1RE_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=100110 d1a=1 *)
Lemma sbc7_3095_12 : ~halts (TM_from_str "1RB0LE_0LC0RA_0LE0RD_1RE0LC_1LF0RB_1LD1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_0RE0LD_1LE0RC_1RF0LB_1RD1RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_3095_13 : ~halts (TM_from_str "1RB0LE_0LC0RA_0LE0RD_1RE0LC_1LF0RG_1LD1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_0RE0LD_1LE0RC_1RF0LG_1RD1RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=100110 d1a=1 *)
Lemma sbc7_3095_14 : ~halts (TM_from_str "1RB0LE_0LC0RA_0LG0RD_1RE0LC_1LF0RB_1LD1LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_0RG0LD_1LE0RC_1RF0LB_1RD1RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.
