(* SBC7_4728.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4728) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4728_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF1RD_0LB1LE_1RB0LC_1LE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF1LD_0RB1RE_1LB0RC_1RE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4728_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG0LD_1LE---_1RF0LC_1LD0RA_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RG0RD_1RE---_1LF0RC_1RD0LA_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4728_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG1RD_0LE1LE_0RB0LF_1LG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RG1LD_0RE1RE_0LB0RF_1RG---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4728_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG1RD_0LE1LE_0RB0LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RG1LD_0RE1RE_0LB0RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4728_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE---_1LF0LG_1LB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE---_1RF0RG_1RB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4728_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE---_1LF0LG_1LB0RG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE---_1RF0RG_1RB0LG_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4728_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE---_1LF0LG_1LB1RE_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE---_1RF0RG_1RB1LE_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4728_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE---_1LF0LG_1LB1RE_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE---_1RF0RG_1RB1LE_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4728_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE---_1LF0LG_1LB1RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE---_1RF0RG_1RB1LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4728_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE---_1LF0LG_1LB1RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE---_1RF0RG_1RB1LG_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4728_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE---_1LF1LG_1LB0RE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE---_1RF1RG_1RB0LE_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4728_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE---_1LF1LG_1LB1RG_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE---_1RF1RG_1RB1LG_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4728_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE0LD_1LF0LG_1LB1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE0RD_1RF0RG_1RB1LC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4728_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE0LD_1LF0LG_1LB1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE0RD_1RF0RG_1RB1LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4728_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE0LD_1LF1LG_1LB0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE0RD_1RF1RG_1RB0LE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.
