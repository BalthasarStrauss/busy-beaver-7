(* SBC7_13759.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13759) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13759_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE1RD_1LA0RA_1RB0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_13759_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD1RF_1RE1LF_0LD---_1LA1RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B F [1] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC0RA_0LF0LA_1LD0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC0LA_0RF0RA_1RD0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC0RA_0LF0LA_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC0LA_0RF0RA_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC0RA_0LF0LA_1RC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC0LA_0RF0RA_1LC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC0RA_0LF0LA_1RC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC0LA_0RF0RA_1LC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13759_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC0RA_0LF0LG_1RC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC0LA_0RF0RG_1LC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13759_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC0RA_0LF0LG_1RC0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC0LA_0RF0RG_1LC0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC0RA_0LF0RC_1LD0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC0LA_0RF0LC_1RD0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC0RB_0LF0RC_1RC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC0LB_0RF0LC_1LC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC1LC_0LF0RC_0LG0LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC1RC_0RF0LC_0RG0RD_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC1LC_0LF0RC_0LG0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC1RC_0RF0LC_0RG0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC1LC_0LF0RC_1LG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC1RC_0RF0LC_1RG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC1LC_0LF0RC_1LG0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC1RC_0RF0LC_1RG0RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13759_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC1LC_0LF0RC_1LG0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_1RC1RC_0RF0LC_1RG0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
