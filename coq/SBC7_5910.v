(* SBC7_5910.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5910) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5910_00 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_5910_01 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD0RD_1RA1LE_0LF1RF_0RB0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD0LD_1LA1RE_0RF1LF_0LB0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5910_02 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LB_---0RF_1LA0LD_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RB_---0LF_1RA0RD_0LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5910_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LB_---0RF_1LA0LD_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RB_---0LF_1RA0RD_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_5910_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LB_---0RF_1LA0LF_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RB_---0LF_1RA0RF_0LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_5910_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LB_---0RF_1LA0LF_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RB_---0LF_1RA0RF_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5910_06 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LB_---1RF_0LG1RB_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RB_---1LF_0RG1LB_0LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5910_07 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LB_---1RF_1LF1RB_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RB_---1LF_1RF1LB_0LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_5910_08 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LG_---0RF_1LA0LF_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RG_---0LF_1RA0RF_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5910_09 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LG_---0RF_1RA0LD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RG_---0LF_1LA0RD_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5910_10 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LG_---0RF_1RA0LD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RG_---0LF_1LA0RD_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5910_11 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LG_---0RF_1RA0LF_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RG_---0LF_1LA0RF_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5910_12 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LG_---0RF_1RA0LF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RG_---0LF_1LA0RF_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5910_13 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LG_---1RF_0LG1RB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RG_---1LF_0RG1LB_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_5910_14 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LG_---1RF_1LF1RB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RG_---1LF_1RF1LB_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
