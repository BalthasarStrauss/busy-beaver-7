(* SBC7_6558.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6558) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6558_00 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_1LE0LA_0RD0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_1RE0RA_0LD0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001111 d1=001101 d1a=0011 *)
Lemma sbc7_6558_01 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_1LE0LA_1LF1LF_0LG0LF_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_1RE0RA_1RF1RF_0RG0RF_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6558_02 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_1LE0LA_1RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_1RE0RA_1LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6558_03 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_1LE0LA_1RB0LF_1LG0RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_1RE0RA_1LB0RF_1RG0LE_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6558_04 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_1LE0LA_1RB0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_1RE0RA_1LB0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6558_05 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RE_1LE0LA_0RD0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LE_1RE0RA_0LD0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6558_06 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RE_1LE0LA_1RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LE_1RE0RA_1LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6558_07 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RE_1LE0LA_1RB0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LE_1RE0RA_1LB0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6558_08 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LA_1LE0RE_1RC0LF_0LA0LD_0LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6558_09 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LA_1LE0RE_1RC0LF_0LA0LF_0LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6558_10 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LE_1LC0RF_0RE0LD_1RA0LB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6558_11 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LE_1LC0RF_0RE0LD_1RA1RD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6558_12 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LF_0RE1LA_1LB1RC_0LC1RA_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6558_13 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LF_0RE1LA_1LF1RC_0LC1RA_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6558_14 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1RA_1LE0LD_1RF1LD_0LG0RC_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
