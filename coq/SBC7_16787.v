(* SBC7_16787.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16787) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16787_00 : ~halts (TM_from_str "1RB1RC_1LC1RD_---0LD_1LA1LE_0LG0RF_0LD1RA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_---0RD_1RA1RE_0RG0LF_0RD1LA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16787_01 : ~halts (TM_from_str "1RB1RC_1LC1RD_---0LD_1LA1LE_0LG0RF_1LA1RA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_---0RD_1RA1RE_0RG0LF_1RA1LA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_16787_02 : ~halts (TM_from_str "1RB1RC_1LC1RD_---1LD_1RA1LE_0LG0LF_1LA0RE_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_---1RD_1LA1RE_0RG0RF_1RA0LE_0LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_16787_03 : ~halts (TM_from_str "1RB1RC_1LC1RD_---1LD_1RA1LE_0LG0LF_1LA0RG_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_---1RD_1LA1RE_0RG0RF_1RA0LG_0LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16787_04 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LD0LD_0RE0LA_0LF0RG_1RG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16787_05 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LD0LD_0RE0LA_1LF0RG_1RF0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16787_06 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LD0LD_1RE0LA_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16787_07 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LD0LD_1RE0LA_0RB0RF_0LF0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16787_08 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LD0LD_1RE0LA_0RB1LF_0RB0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16787_09 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LD1RB_1RE0LG_0LE1RF_0RB---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16787_10 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LE1RD_0RB1RC_---1LF_0LG0RE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_0RE1LD_0LB1LC_---1RF_0RG0LE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16787_11 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LF1RD_0RB1LE_0LG0RA_---1LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_0RF1LD_0LB1RE_0RG0LA_---1RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16787_12 : ~halts (TM_from_str "1RB1RC_1LC1RD_0RB1RD_1RE0LE_0RA1LF_0LD0LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16787_13 : ~halts (TM_from_str "1RB1RC_1LC1RD_0RD0LD_1RE0LG_0LE1RF_0RB---_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16787_14 : ~halts (TM_from_str "1RB1RC_1LC1RD_0RG1RB_0LE---_1RG0LF_1LC1LE_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
