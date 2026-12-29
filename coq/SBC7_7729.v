(* SBC7_7729.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7729) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7729_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RB_0LE0RG_1LA0LD_0RC0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LB_0RE0LG_1RA0RD_0LC0LD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7729_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RB_0LE1LG_1LA0LD_0RC0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LB_0RE1RG_1RA0RD_0LC0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7729_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RB_0LE1LG_1LA0LD_0RC0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LB_0RE1RG_1RA0RD_0LC0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7729_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RB_0LE1LG_1LA0LD_0RC0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LB_0RE1RG_1RA0RD_0LC0LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7729_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RB_0LE1LG_1LA0LD_0RC0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LB_0RE1RG_1RA0RD_0LC0LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7729_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RB_0LE1RG_1LA0LD_0RC0RD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LB_0RE1LG_1RA0RD_0LC0LD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7729_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RE_0LE0LF_0LB1RE_0RG---_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LE_0RE0RF_0RB1LE_0LG---_0LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_7729_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RF_1LE0RA_1LB1LG_0RD1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LF_1RE0LA_1RB1RG_0LD1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_7729_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RF_1LE1LD_1LB1LG_0RD1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LF_1RE1RD_1RB1RG_0LD1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_7729_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LA_1RE0LG_1RB0RF_---1RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RA_1LE0RG_1LB0LF_---1LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7729_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LB_1LE0RE_1RB0LC_---1RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RB_1RE0LE_1LB0RC_---1LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7729_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LA0RA_1RB1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RA0LA_1LB1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7729_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LA0RF_1RB1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RA0LF_1LB1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7729_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LA0RF_1RE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RA0LF_1LE1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7729_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LF0RA_1RB1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RF0LA_1LB1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
