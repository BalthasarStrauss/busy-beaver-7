(* SBC7_10196.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10196) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10196_00 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1LB_0LA0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1RB_0RA0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10196_01 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1LB_0LA0RA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1RB_0RA0LA_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10196_02 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1LB_0LA0RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1RB_0RA0LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10196_03 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1LB_0LA0RA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1RB_0RA0LA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=01 *)
Lemma sbc7_10196_04 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1RC_0LA0RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1LC_0RA0LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=01 *)
Lemma sbc7_10196_05 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1RC_0LA0RA_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1LC_0RA0LA_0RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=01 *)
Lemma sbc7_10196_06 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1RC_0LA0RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1LC_0RA0LA_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10196_07 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1RD_0LA0RA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1LD_0RA0LA_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10196_08 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10196_09 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10196_10 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10196_11 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_0RE0LF_1LF1RD_0LA0RC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_0LE0RF_1RF1LD_0RA0LC_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10196_12 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LC0LG_0RF0LC_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10196_13 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LC1RA_0RF0LA_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10196_14 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LC1RA_1LC0RF_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
