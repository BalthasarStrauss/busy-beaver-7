(* SBC7_7773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7773_00 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7773_01 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LC_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RC_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7773_02 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LD_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RD_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7773_03 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7773_04 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RG0LD_1LE1LF_0RD0LF_0LC---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LG0RD_1RE1RF_0LD0RF_0RC---_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7773_05 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE0LF_1LB0LF_0LG0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE0RF_1RB0RF_0RG0LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7773_06 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE0LG_1LB0LF_0LC0RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE0RG_1RB0RF_0RC0LE_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7773_07 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE0RA_1LC0LF_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE0LA_1RC0RF_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7773_08 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE0RA_1LC0LF_0LG1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE0LA_1RC0RF_0RG1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7773_09 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE0RC_1LC0LF_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE0LC_1RC0RF_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7773_10 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE0RC_1LC0LF_0LG1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE0LC_1RC0RF_0RG1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7773_11 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE0RC_1LC0LF_0LG1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE0LC_1RC0RF_0RG1LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7773_12 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE0RF_1LF0LG_0LB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE0LF_1RF0RG_0RB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7773_13 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE1LA_1LB0LF_0LG0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE1RA_1RB0RF_0RG0LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7773_14 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE1LA_1LF0LG_0LB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE1RA_1RF0RG_0RB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
