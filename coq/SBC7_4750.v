(* SBC7_4750.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4750) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4750_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB0LA_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4750_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB0RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB0LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4750_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB0RB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB0LB_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4750_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB0RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB0LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4750_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB0RB_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB0LB_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4750_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB0RE_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB0LE_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4750_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB0LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4750_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB1LB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB1RB_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4750_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB1LB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB1RB_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4750_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1RA0LF_0LC0LC_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1LA0RF_0RC0RC_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4750_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1RA0LF_0LC0RA_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1LA0RF_0RC0LA_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4750_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1RA0LF_0LC0RA_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1LA0RF_0RC0LA_1RG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4750_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1RA0LF_0LC0RE_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1LA0RF_0RC0LE_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4750_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1RA0LF_0LC0RE_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1LA0RF_0RC0LE_1RG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4750_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1RA0LF_0LC0RG_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1LA0RF_0RC0LG_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
