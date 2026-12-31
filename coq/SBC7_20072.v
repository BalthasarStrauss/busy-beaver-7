(* SBC7_20072.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20072) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20072_00 : ~halts (TM_from_str "1RB1RC_0LA0LE_1LD0LB_0RF1RE_0LG1RD_1LE1RD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_1RD0RB_0LF1LE_0RG1LD_1RE1LD_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20072_01 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD0LC_1LE1RF_1LA0RC_0RE0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20072_02 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD0LC_1LE1RF_1LA0RG_0RE0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20072_03 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD0LC_1LE1RG_1LA0RC_---0RB_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20072_04 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD0RG_1RE1RB_1LF1RA_1LD1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20072_05 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD0RG_1RE1RB_1RF1RA_1LD1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20072_06 : ~halts (TM_from_str "1RB1RC_0LA0LF_1LD1LG_0RE1LC_0RB1LE_1RD0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1RD1RG_0LE1RC_0LB1RE_1LD0RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20072_07 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0LB_0RE1LC_1LF1RD_0LG0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD0RB_0LE1RC_1RF1LD_0RG0RA_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20072_08 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0LB_0RE1LC_1LF1RD_0LG1RD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD0RB_0LE1RC_1RF1LD_0RG1LD_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20072_09 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0LB_0RE1RF_1LF1RD_0LG1RD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD0RB_0LE1LF_1RF1LD_0RG1LD_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20072_10 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0RE_0RE---_0RF1RC_1LF1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD0LE_0LE---_0LF1LC_1RF1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20072_11 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD1LB_1LE0RC_1LB0LE_0LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD1RB_1RE0LC_1RB0RE_0RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20072_12 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD1LC_1LE0RC_1LB0LE_0LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD1RC_1RE0LC_1RB0RE_0RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20072_13 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD---_1RE1LF_0RF0LB_1LG0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD---_1LE1RF_0LF0RB_1RG0LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10111 d1=11111 d1a=11 *)
Lemma sbc7_20072_14 : ~halts (TM_from_str "1RB1RC_0LA0LG_1RD0RF_1LE0RA_1RA1LE_---0RG_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1;1;1;1] [0] [1;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;0] 15000%N. Qed.
