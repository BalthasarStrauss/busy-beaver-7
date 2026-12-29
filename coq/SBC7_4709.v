(* SBC7_4709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4709_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_1LE---_1RF0LG_0LG0RA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_1RE---_1LF0RG_0RG0LA_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4709_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE---_0RF0LG_1LD1LA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE---_0LF0RG_1RD1RA_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4709_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE---_0RF0LG_1LD1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE---_0LF0RG_1RD1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4709_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE---_0RF0LG_1LD1LA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE---_0LF0RG_1RD1RA_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4709_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE---_0RF0LG_1LD1LA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE---_0LF0RG_1RD1RA_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4709_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE---_1RA0LF_0LG1LD_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE---_1LA0RF_0RG1RD_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4709_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE---_1RB0LF_0LG1LD_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE---_1LB0RF_0RG1RD_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4709_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE---_1RF0LG_1LD0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE---_1LF0RG_1RD0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4709_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE---_1RF0LG_1LD0RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE---_1LF0RG_1RD0LA_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4709_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE---_1RF0LG_1LD0RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE---_1LF0RG_1RD0LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4709_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE---_1RF0LG_1LD0RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE---_1LF0RG_1RD0LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4709_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE0RA_1LC0LG_0LA1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE0LA_1RC0RG_0RA1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4709_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE0RF_1LC0LG_1LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE0LF_1RC0RG_1RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4709_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE0RG_1LC0LG_1LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE0LG_1RC0RG_1RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4709_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE1LB_0RD0LG_0LA1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE1RB_0LD0RG_0RA1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
