(* SBC7_10125.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10125) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_00 : ~halts (TM_from_str "1RB1LG_0LC---_0LD1RC_1LF1RE_0RD0LF_0LA0RA_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RD1LC_1RF1LE_0LD0RF_0RA0LA_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_01 : ~halts (TM_from_str "1RB1LG_0LC---_0LD1RC_1LF1RE_0RD0LF_0LA0RA_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RD1LC_1RF1LE_0LD0RF_0RA0LA_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_02 : ~halts (TM_from_str "1RB1LG_0LC---_0LF1RD_0RE0RB_1LF0RF_0LA1LD_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RF1LD_0LE0LB_1RF0LF_0RA1RD_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_03 : ~halts (TM_from_str "1RB1LG_0LC---_0LF1RD_0RE0RB_1LF0RF_0LA1LD_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RF1LD_0LE0LB_1RF0LF_0RA1RD_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_04 : ~halts (TM_from_str "1RB1LG_0LC---_0LF1RD_0RE0RB_1LF0RF_0LA1RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RF1LD_0LE0LB_1RF0LF_0RA1LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_05 : ~halts (TM_from_str "1RB1LG_0LC---_0LF1RD_0RE0RB_1LF0RF_0LA1RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RF1LD_0LE0LB_1RF0LF_0RA1LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_06 : ~halts (TM_from_str "1RB1LG_0LC---_0LF1RD_0RE0RB_1LF0RF_0LA1RD_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RF1LD_0LE0LB_1RF0LF_0RA1LD_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10125_07 : ~halts (TM_from_str "1RB1LG_0LC---_0LF1RD_0RE0RB_1LF1RD_0LA0RA_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RF1LD_0LE0LB_1RF1LD_0RA0LA_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_08 : ~halts (TM_from_str "1RB1LG_0LC---_0LF1RD_0RE0RB_1LF1RD_0LA0RA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RF1LD_0LE0LB_1RF1LD_0RA0LA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_09 : ~halts (TM_from_str "1RB1LG_0LC---_0RA1RD_0RE0LF_1LF0RF_0LA0LC_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LA1LD_0LE0RF_1RF0LF_0RA0RC_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10125_10 : ~halts (TM_from_str "1RB1LG_0LC---_0RA1RD_0RE0LF_1LF1RD_0LA0RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LA1LD_0LE0RF_1RF1LD_0RA0LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_11 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF0RF_0LA1LB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF0LF_0RA1RB_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_12 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF0RF_0LA1LB_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF0LF_0RA1RB_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_13 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF0RF_0LA1LB_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF0LF_0RA1RB_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10125_14 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF0RF_0LA1LB_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF0LF_0RA1RB_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
