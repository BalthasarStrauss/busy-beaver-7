(* SBC7_7705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7705_00 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0RB_1RE1LD_1LD1RF_1RA0RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7705_01 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0RD_0LE0RB_1RF1LC_0RC---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0LD_0RE0LB_1LF1RC_0LC---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7705_02 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0RE_1RC0LF_1RC0RE_1LB---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0LE_1LC0RF_1LC0LE_1RB---_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_7705_03 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD1LB_1RE1LE_1RB0RF_0RD0LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD1RB_1LE1RE_1LB0LF_0LD0RF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_7705_04 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD1LB_1RE1LE_1RB0RF_0RD1RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD1RB_1LE1RE_1LB0LF_0LD1LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7705_05 : ~halts (TM_from_str "1RB1LC_1LA0LG_1RD0LF_0RE1RD_1LB1LE_1LD0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1LD0RF_0LE1LD_1RB1RE_1RD0RA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7705_06 : ~halts (TM_from_str "1RB1LC_1LA0LG_1RD0RB_1RE1LD_1LD1RF_1RA0RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_7705_07 : ~halts (TM_from_str "1RB1LC_1LA0LG_1RD1LE_---0RE_0LF1RF_1RB0LG_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1LD1RE_---0LE_0RF1LF_1LB0RG_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7705_08 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD---_0RE1RD_1LE1LF_1LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD---_0LE1LD_1RE1RF_1RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7705_09 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD---_1LE1RD_0LB1LF_0RG0LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD---_1RE1LD_0RB1RF_0LG0RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7705_10 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD---_1LE1RD_0LB1LF_0RG0LE_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD---_1RE1LD_0RB1RF_0LG0RE_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7705_11 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD---_1LE1RD_0LB1LF_0RG0LE_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD---_1RE1LD_0RB1RF_0LG0RE_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7705_12 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD0LF_0RE1RD_1LB---_0LB0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD0RF_0LE1LD_1RB---_0RB0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7705_13 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD0LG_1LE1RD_0LB1LF_0RC0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD0RG_1RE1LD_0RB1RF_0LC0RE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7705_14 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD0LG_1LE1RD_0LB1LF_1RC0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD0RG_1RE1LD_0RB1RF_1LC0RE_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
