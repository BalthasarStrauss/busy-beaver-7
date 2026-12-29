(* SBC7_4335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_4335_00 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1LE_1LF0LA_1LC1LC_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1RE_1RF0RA_1RC1RC_0RF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [0;1;0;0;1;1] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4335_01 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1RF_1LF0LB_0LA0LF_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1LF_1RF0RB_0RA0RF_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4335_02 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1RF_1LF1RD_0LA0LF_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1LF_1RF1LD_0RA0RF_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=0100 d1a=- *)
Lemma sbc7_4335_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1RG_0LF0RD_0LA0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1LG_0RF0LD_0RA0RF_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=0100 d1a=- *)
Lemma sbc7_4335_04 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1RG_0LF0RD_0LA0LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1LG_0RF0LD_0RA0RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=0100 d1a=- *)
Lemma sbc7_4335_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1RG_0LF0RF_0LA0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1LG_0RF0LF_0RA0RF_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=0100 d1a=- *)
Lemma sbc7_4335_06 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1RG_0LF0RF_0LA0LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1LG_0RF0LF_0RA0RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=0100 d1a=- *)
Lemma sbc7_4335_07 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1RG_0LF1RB_0LA0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1LG_0RF1LB_0RA0RF_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=0100 d1a=- *)
Lemma sbc7_4335_08 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1RG_0LF1RB_0LA0LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1LG_0RF1LB_0RA0RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4335_09 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_1LD0LE_1LF0RF_0LA0LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_1RD0RE_1RF0LF_0RA0RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4335_10 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_1LD0LE_1LF1RB_0LA0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_1RD0RE_1RF1LB_0RA0RF_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4335_11 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_1LD0LE_1LF1RB_0LA0LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_1RD0RE_1RF1LB_0RA0RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_4335_12 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_1LD1LE_1LF1LB_0LG0LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_1RD1RE_1RF1RB_0RG0RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4335_13 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_1LD1LE_1LF1LB_0LG0RD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_1RD1RE_1RF1RB_0RG0LD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4335_14 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_1LD1LE_1LF1LB_0LG1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_1RD1RE_1RF1RB_0RG1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
