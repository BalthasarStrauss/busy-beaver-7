(* SBC7_3772.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3772) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_00 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RB1LE_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_01 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RB1RE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_02 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RB1RE_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_03 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RD0LC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_04 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RD0LF_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_05 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RD1LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_06 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RD1RE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_07 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RF_0RD0LC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_08 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RF_0RD0LF_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_09 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RF_0RD1LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3772_10 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RF_0RD1RE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3772_11 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1RE0RA_1LA0LC_1LG1LC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0LD1LC_1LE0LA_1RA0RC_1RG1RC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3772_12 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1RE0RA_1LA0RB_1LG1LC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0LD1LC_1LE0LA_1RA0LB_1RG1RC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3772_13 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1RE0RA_1LA0RB_1LG1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0LD1LC_1LE0LA_1RA0LB_1RG1RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3772_14 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1RE0RA_1LA0RD_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0LD1LC_1LE0LA_1RA0LD_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
