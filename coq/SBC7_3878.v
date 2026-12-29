(* SBC7_3878.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3878) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3878_00 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LA_1RE1LE_1LC0LG_1LC---_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_01 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LB_1LE0RA_0RG1LF_0LD1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RB_1RE0LA_0LG1RF_0RD1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_02 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LB_1LE0RA_1RG1LF_0LD1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RB_1RE0LA_1LG1RF_0RD1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3878_03 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LD_1LB0RG_1LA1RB_1LA0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_3878_04 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LD_1LE0LG_0RA1LF_1LC---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RD_1RE0RG_0LA1RF_1RC---_0LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_05 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LD_1LE0RA_0RG1LF_0LD1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RD_1RE0LA_0LG1RF_0RD1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_06 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LD_1LE0RA_1RG1LF_0LD1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RD_1RE0LA_1LG1RF_0RD1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_07 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LF_1LE0RA_0RF1LF_0LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RF_1RE0LA_0LF1RF_0RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_08 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LG_1LE0RA_1LC1LF_0LD0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RG_1RE0LA_1RC1RF_0RD0RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_09 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LG_1LE0RA_1LC1LF_0LD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RG_1RE0LA_1RC1RF_0RD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_10 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LG_1LE0RA_1LC1LF_0LD0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RG_1RE0LA_1RC1RF_0RD0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_11 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LG_1LE0RA_1LC1LF_0LD1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RG_1RE0LA_1RC1RF_0RD1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_12 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LG_1LE0RA_1LC1LF_0LD1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RG_1RE0LA_1RC1RF_0RD1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_13 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LG_1LE0RA_1RC1LF_0LD0LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RG_1RE0LA_1LC1RF_0RD0RB_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3878_14 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LG_1LE0RA_1RC1LF_0LD0RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RG_1RE0LA_1LC1RF_0RD0LF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
