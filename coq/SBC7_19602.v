(* SBC7_19602.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19602) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19602_00 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RD0LB_0LA1RE_1RF0RG_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19602_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RD0LB_0LA1RE_1RF0RG_---1LD_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19602_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RD0LB_0RC1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19602_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RD0LB_0RC1RE_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19602_04 : ~halts (TM_from_str "1RB1LD_1LC1RC_---1LA_1LG1RE_0RF0RD_0LA0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_---1RA_1RG1LE_0LF0LD_0RA0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19602_05 : ~halts (TM_from_str "1RB1LD_1LC1RC_0LE0LD_1LC0LG_1LA0RF_1RE1LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0RE0RD_1RC0RG_1RA0LF_1LE1RF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19602_06 : ~halts (TM_from_str "1RB1LD_1LC1RC_0LE1RA_0LF0LE_1LA0RA_0LG0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0RE1LA_0RF0RE_1RA0LA_0RG0RE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19602_07 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RA0LB_1LE---_1LA0LF_0LG0RF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LA0RB_1RE---_1RA0RF_0RG0LF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19602_08 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RA0LB_1LE---_1LA0LF_1LG0RA_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LA0RB_1RE---_1RA0RF_1RG0LA_0LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19602_09 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RA0LB_1LE---_1LA0LF_1LG0RA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LA0RB_1RE---_1RA0RF_1RG0LA_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19602_10 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RA0RA_0LE0LF_1LA0RA_1LG---_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LA0LA_0RE0RF_1RA0LA_1RG---_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19602_11 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LD0RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19602_12 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LD1RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19602_13 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LA0RD_0LF1LE_0RB1LG_1RE0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_0RA0LD_0RF1RE_0LB1RG_1LE0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19602_14 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LE0RA_0RB0LF_1RD0LD_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
