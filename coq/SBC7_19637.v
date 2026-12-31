(* SBC7_19637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19637_00 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_1LC1LC_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_1RC1RC_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19637_01 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_1LC1LC_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_1RC1RC_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19637_02 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_1LC1LC_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_1RC1RC_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19637_03 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_1LC1LC_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_1RC1RC_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19637_04 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_1LC1LE_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_1RC1RE_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19637_05 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_0LA0LE_1LF0LG_0LB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_0RA0RE_1RF0RG_0RB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19637_06 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_0LF0LE_1RC0RD_0LG---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_0RF0RE_1LC0LD_0RG---_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19637_07 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_1RB0LE_1LF0LG_0LB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_1LB0RE_1RF0RG_0RB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19637_08 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RD_0RF0LE_0RB---_0LB1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LD_0LF0RE_0LB---_0RB1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19637_09 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LB0RD_1RF0LE_1LB0LC_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19637_10 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LB0RE_1LB0LD_1RF0LC_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19637_11 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LB0RE_1LB0LD_1RF0LD_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19637_12 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LF_0LF1LE_0LA0LG_0RA0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RF_0RF1RE_0RA0RG_0LA0LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19637_13 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LF_0LF1LE_0LA0LG_0RE0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RF_0RF1RE_0RA0RG_0LE0LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19637_14 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LF_0LF1LE_0LA0LG_1RB0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RF_0RF1RE_0RA0RG_1LB0LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
