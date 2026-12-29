(* SBC7_6228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_6228_00 : ~halts (TM_from_str "1RB0RF_1LC---_0LF0RD_1RG0RE_1LC1RD_0LD1LE_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6228_01 : ~halts (TM_from_str "1RB0RF_1LC---_0LG1LD_1LE0RE_1RA0LC_1RE0RD_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6228_02 : ~halts (TM_from_str "1RB0RF_1LC---_0LG1LD_1LE1RA_1RA1LC_1LG0RD_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RG1RD_1RE1LA_1LA1RC_1RG0LD_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6228_03 : ~halts (TM_from_str "1RB0RF_1LC---_0RA1LD_1LE1LD_1RA0LG_0RE0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LA1RD_1RE1RD_1LA0RG_0LE0RF_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6228_04 : ~halts (TM_from_str "1RB0RF_1LC---_0RA1LD_1LE1LD_1RA0LG_0RE1RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LA1RD_1RE1RD_1LA0RG_0LE1LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6228_05 : ~halts (TM_from_str "1RB0RF_1LC---_0RA1LD_1LE1LF_1RC1LF_0LG0LE_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LA1RD_1RE1RF_1LC1RF_0RG0RE_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6228_06 : ~halts (TM_from_str "1RB0RF_1LC---_0RA1RD_1LE1LD_1RA0LG_0RE0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LA1LD_1RE1RD_1LA0RG_0LE0RF_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6228_07 : ~halts (TM_from_str "1RB0RF_1LC---_0RA1RD_1LE1LD_1RA0LG_0RE1RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LA1LD_1RE1RD_1LA0RG_0LE1LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6228_08 : ~halts (TM_from_str "1RB0RF_1LC---_0RA1RD_1RA0LE_1LD1LE_1RG1RE_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6228_09 : ~halts (TM_from_str "1RB0RF_1LC---_0RA1RD_1RA0LE_1LD1LE_1RG1RE_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6228_10 : ~halts (TM_from_str "1RB0RF_1LC---_0RA1RD_1RA0LE_1LD1LE_1RG1RG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_6228_11 : ~halts (TM_from_str "1RB0RF_1LC---_0RC1LD_1LE1LB_1RA0LG_0RE0LF_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LC1RD_1RE1RB_1LA0RG_0LE0RF_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_6228_12 : ~halts (TM_from_str "1RB0RF_1LC---_0RC1LD_1LE1LB_1RA0LG_0RE1RA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LC1RD_1RE1RB_1LA0RG_0LE1LA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_6228_13 : ~halts (TM_from_str "1RB0RF_1LC---_0RD1LD_1LE1LB_1RA0LG_0RE0LF_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LD1RD_1RE1RB_1LA0RG_0LE0RF_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_6228_14 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1LE1LB_1RA0LG_0RE1RA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LE1RD_1RE1RB_1LA0RG_0LE1LA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.
