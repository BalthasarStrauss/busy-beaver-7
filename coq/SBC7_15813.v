(* SBC7_15813.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15813) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LF0LA_0LC1RB_0RE0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RF0RA_0RC1LB_0LE0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LF0LA_0LC1RB_0RE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RF0RA_0RC1LB_0LE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LF0LA_0LC1RB_0RE1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RF0RA_0RC1LB_0LE1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LF0LA_1LC1RB_0RE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RF0RA_1RC1LB_0LE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LC0LA_0LF1RB_0RF0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_1RC0RA_0RF1LB_0LF0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LC0LA_0LG1RB_0RF0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_1RC0RA_0RG1LB_0LF0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LC0LA_0LG1RB_0RG0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_1RC0RA_0RG1LB_0LG0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LC0LA_1LG1RB_---0RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_1RC0RA_1RG1LB_---0LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LC0LA_1LG1RB_0RF0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_1RC0RA_1RG1LB_0LF0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LC0LA_1LG1RB_1LG0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_1RC0RA_1RG1LB_1RG0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LF0LA_0RE1RB_1RG---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_1RF0RA_0LE1LB_1LG---_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LF_0LG0LE_1LF1LD_0RF1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RF_0RG0RE_1RF1RD_0LF1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15813_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LG_0LC0LE_1LF1LD_0RG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RG_0RC0RE_1RF1RD_0LG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_15813_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_0LC0LE_1LD0LG_1LB0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LA_0RC0RE_1RD0RG_1RB0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A A D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_15813_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_0LC0LE_1LD0LG_1LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LA_0RC0RE_1RD0RG_1RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A A D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
