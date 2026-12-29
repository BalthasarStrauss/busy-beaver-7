(* SBC7_7230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7230_00 : ~halts (TM_from_str "1RB1LB_0LC0RE_0RG0LD_1LA---_1RF1RB_1LG1LB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0LG0RD_1RA---_1LF1LB_1RG1RB_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7230_01 : ~halts (TM_from_str "1RB1LB_0LC0RE_0RG1LD_1RB0LE_1LF0RA_1LD1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0LG1RD_1LB0RE_1RF0LA_1RD1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7230_02 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1LE_1LG1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1RE_1RG1LB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7230_03 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1RB_1LG0RG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1LB_1RG0LG_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7230_04 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1RB_1LG1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1LB_1RG1LB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7230_05 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1RB_1LG1RB_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1LB_1RG1LB_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7230_06 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1RB_1LG1RB_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1LB_1RG1LB_1RG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7230_07 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1RB_1LG1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1LB_1RG1LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7230_08 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1RG_1LG1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1LG_1RG1LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_7230_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_1RF0LF_0RG1LB_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_1LF0RF_0LG1RB_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7230_10 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_1RF0LG_1LG1LB_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_1LF0RG_1RG1RB_0LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_7230_11 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_1RF1RB_0RG1LB_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_1LF1LB_0LG1RB_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7230_12 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_1RF1RB_1LF1LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_1LF1LB_1RF1RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7230_13 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_1RF1RB_1LF1LG_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_1LF1LB_1RF1RG_1RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7230_14 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_1RF1RB_1LG1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_1LF1LB_1RG1RB_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
