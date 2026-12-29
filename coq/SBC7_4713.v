(* SBC7_4713.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4713) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LB_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4713_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RB_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LB_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4713_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RB_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LB_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4713_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RB_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LB_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4713_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RB_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LB_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RB_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LB_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RB_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LB_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RC_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LC_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RC_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LC_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RE_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LE_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RB_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LB_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RB_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4713_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LB_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RB_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
