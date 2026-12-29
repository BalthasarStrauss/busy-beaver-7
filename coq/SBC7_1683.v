(* SBC7_1683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1683_00 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RF_0LE1LD_1RB1RF_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1683_01 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RF_0LE1LD_1RB1RF_0RA0RG_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1683_02 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RF_0LE1LD_1RB1RF_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1683_03 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RF_0LE1LD_1RB1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1683_04 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RF_0LE1LD_1RE1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1683_05 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RF_0LE1LD_1RE1RF_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1683_06 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RG_0LE1LD_1RF1RG_1RC0RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1683_07 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0RF_1LE0LD_0LF0LA_0RG1LF_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_1RD0LF_1RE0RD_0RF0RA_0LG1RF_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1683_08 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0RF_1LE0LD_0LF0LA_1RG1LF_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_1RD0LF_1RE0RD_0RF0RA_1LG1RF_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1683_09 : ~halts (TM_from_str "1RB0LB_1RC---_1LD1RF_0LC1RE_0LA1LE_0RD0RG_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1683_10 : ~halts (TM_from_str "1RB0LB_1RC---_1RD1LG_0RE0LF_1LF0RF_0LC0RF_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_1LD1RG_0LE0RF_1RF0LF_0RC0LF_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1683_11 : ~halts (TM_from_str "1RB0LB_1RC---_1RD1LG_0RE0LF_1LF0RF_0LC1RD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_1LD1RG_0LE0RF_1RF0LF_0RC1LD_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1683_12 : ~halts (TM_from_str "1RB0LB_1RC---_1RD1LG_1LE0RE_0LC1RF_0RD0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_1LD1RG_1RE0LE_0RC1LF_0LD0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1683_13 : ~halts (TM_from_str "1RB0LB_1RC0LB_0LD0RE_1RE1LB_1RF---_1LA0RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1683_14 : ~halts (TM_from_str "1RB0LB_1RC0LB_0LD0RE_1RE1LB_1RF---_1LA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
