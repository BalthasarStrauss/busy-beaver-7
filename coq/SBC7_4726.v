(* SBC7_4726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_1LB0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_1RB0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_1LB0LG_1RG0LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_1RB0RG_1LG0RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_1LB0LG_1RG0LD_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_1RB0RG_1LG0RD_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_1RA0LC_1LG1RE_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_1LA0RC_1RG1LE_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_1RA0LC_1LG1RE_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_1LA0RC_1RG1LE_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_1RA0LC_1LG1RE_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_1LA0RC_1RG1LE_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_1RB0LC_1LG1RE_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_1LB0RC_1RG1LE_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_1RB0LC_1LG1RE_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_1LB0RC_1RG1LE_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_1RB0LC_1LG1RE_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_1LB0RC_1RG1LE_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4726_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE0LF_1LB1LG_1RB0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE0RF_1RB1RG_1LB0RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4726_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE0LF_1LB1LG_1RB0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE0RF_1RB1RG_1LB0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1RE_0LB0LG_1RA---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1LE_0RB0RG_1LA---_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1RF_0LB0LG_1RA0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1LF_0RB0RG_1LA0RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1RF_0LB0LG_1RB0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1LF_0RB0RG_1LB0RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4726_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1RG_0LB0LG_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1LG_0RB0RG_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
