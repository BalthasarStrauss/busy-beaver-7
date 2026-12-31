(* SBC7_15245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15245_00 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1LE_0RE0RC_0RF0LA_1LB1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15245_01 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1LE_0RE0RF_1RA0LA_1RD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15245_02 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1LE_0RE0RF_1RA0LA_1RD1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15245_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1LE_1RE0RC_0RF0LA_0LB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15245_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1LE_1RE0RC_0RF0LA_0LB1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15245_05 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1LE_1RE0RC_0RF0LA_1LB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15245_06 : ~halts (TM_from_str "1RB1LA_0LB0RC_0LD0RA_1RE1LF_1LE1LD_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB0LC_0RD0LA_1LE1RF_1RE1RD_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15245_07 : ~halts (TM_from_str "1RB1LA_0LB0RC_1RD1LE_1RE---_1RF0LE_1RG0RB_0LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15245_08 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RB_0RE0RG_1LF0RD_0LE1RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15245_09 : ~halts (TM_from_str "1RB1LA_0LC0LC_0RE1LD_1RE1RA_---0RF_1RG1RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15245_10 : ~halts (TM_from_str "1RB1LA_0LC0LD_0RF1RD_0RE0RG_1LF1RC_0LA0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15245_11 : ~halts (TM_from_str "1RB1LA_0LC0LD_0RG1RD_0RE0RF_1LA1RC_1LG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15245_12 : ~halts (TM_from_str "1RB1LA_0LC0LD_1RB0RD_1RE0RF_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RD_1LB0LD_1LE0LF_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15245_13 : ~halts (TM_from_str "1RB1LA_0LC0LD_1RE1LA_0RE1LC_---0RF_1RG1LA_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_15245_14 : ~halts (TM_from_str "1RB1LA_0LC0LE_0RG1RD_1LB---_0LF1RC_1LG0RB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RE_0LG1LD_1RB---_0RF1LC_1RG0LB_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
