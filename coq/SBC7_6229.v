(* SBC7_6229.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6229) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_6229_00 : ~halts (TM_from_str "1RB0RF_1LC---_0RF1RD_1LE0LC_1RA0LD_1RG0RF_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6229_01 : ~halts (TM_from_str "1RB0RF_1LC---_0RF1RD_1LE1LD_1RA0LG_0RB1RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LF1LD_1RE1RD_1LA0RG_0LB1LA_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6229_02 : ~halts (TM_from_str "1RB0RF_1LC---_0RF1RD_1LE1LD_1RA0LG_0RE0LF_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LF1LD_1RE1RD_1LA0RG_0LE0RF_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6229_03 : ~halts (TM_from_str "1RB0RF_1LC---_0RF1RD_1LE1LD_1RA0LG_0RE1RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LF1LD_1RE1RD_1LA0RG_0LE1LA_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6229_04 : ~halts (TM_from_str "1RB0RF_1LC---_0RG0LD_1LE0RE_1RA1LF_0LC1RC_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LG0RD_1RE0LE_1LA1RF_0RC1LC_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_6229_05 : ~halts (TM_from_str "1RB0RF_1LC---_1LC0LD_1LE1LD_1RA0LG_1RE1RG_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RC0RD_1RE1RD_1LA0RG_1LE1LG_1LC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_6229_06 : ~halts (TM_from_str "1RB0RF_1LC---_1LC1LD_1LE1LB_1RA0LG_0RE0LF_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RC1RD_1RE1RB_1LA0RG_0LE0RF_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_6229_07 : ~halts (TM_from_str "1RB0RF_1LC---_1LC1LD_1LE1LB_1RA0LG_0RE1RA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RC1RD_1RE1RB_1LA0RG_0LE1LA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6229_08 : ~halts (TM_from_str "1RB0RF_1LC---_1LD0LB_1RE0LB_0RA0RF_0RD0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6229_09 : ~halts (TM_from_str "1RB0RF_1LC---_1LD0LB_1RE1LD_0RA1RF_0LG0RE_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6229_10 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LB_1RE0LG_0RA0LF_0RD1RE_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RB_1LE0RG_0LA0RF_0LD1LE_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6229_11 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LB_1RE0LG_0RA0RA_0RD0LF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RB_1LE0RG_0LA0LA_0LD0RF_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6229_12 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LB_1RE0LG_0RA0RA_0RD0LF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RB_1LE0RG_0LA0LA_0LD0RF_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6229_13 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LB_1RE0LG_0RA0RA_0RD1RE_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RB_1LE0RG_0LA0LA_0LD1LE_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6229_14 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LB_1RE0LG_0RA0RA_0RD1RE_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RB_1LE0RG_0LA0LA_0LD1LE_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.
