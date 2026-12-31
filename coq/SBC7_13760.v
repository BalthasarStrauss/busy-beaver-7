(* SBC7_13760.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13760) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC1LC_0LF0RC_1LG0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC1RC_0RF0LC_1RG0RD_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC1LC_0LG0LF_0RG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC1RC_0RG0RF_0LG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13760_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1RB1LE_0RF1RG_---0LC_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1RF1LC_0LF0RC_1LG0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1LF1RC_0RF0LC_1RG0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1RF1LC_0LF0RC_1LG0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1LF1RC_0RF0LC_1RG0RD_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC0RE_1LD0LG_0LE0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC0LE_1RD0RG_0RE0LC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC0RE_1LD1LG_0LE0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC0LE_1RD1RG_0RE0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13760_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC0RE_1RB---_0LG0LE_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC0LE_1LB---_0RG0RE_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_0RE0RA_1LD0LF_1LC---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_0LE0LA_1RD0RF_1RC---_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1LC1RE_0LF0LD_---1LC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_1RC1LE_0RF0RD_---1RC_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1LC1RE_1LF0LD_---0RA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_1RC1LE_1RF0RD_---0LA_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1LC1RE_1LF0LD_---0RE_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_1RC1LE_1RF0RD_---0LE_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13760_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1RE0RD_0LF0LD_---1LC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_1LE0LD_0RF0RD_---1RC_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13760_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1RE1RE_0LF0LD_---1LC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_1LE1LE_0RF0RD_---1RC_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_13760_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0LC_1LG0LF_0LD---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0RC_1RG0RF_0RD---_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [0;0;1] 15000%N. Qed.
