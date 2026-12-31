(* SBC7_18787.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18787) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18787_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_1RE1RB_0RA---_1RA0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_18787_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_0RA1LC_1RF1LE_1RG0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18787_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_0LE0LD_1RC1RB_1RA0LB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18787_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_0LE0LD_1RC1RB_1RA0LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18787_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0RD_0RB1LE_1LA---_1RC1RD_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18787_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0RD_0RB1LE_1LA---_1RC1RE_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18787_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0LD_1RC0LA_---1RA_0RA1RC_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18787_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0RD_0RB1RC_1RF0LG_0LA---_1LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10001 d1=10011 d1a=- *)
Lemma sbc7_18787_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1LE0LA_0RF0RE_0LG1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RC_1RE0RA_0LF0LE_0RG1LE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;0;0;0;1] [1;0;0;1;1] [0;1;1;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_18787_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LB1RB_1RD0RG_0RA0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18787_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0RD_1LE0RB_1LA0LB_1RD1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18787_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0RD_1LE0RB_1LA0LB_1RD1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_18787_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LB1RA_1LA---_1RA0RB_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1] [0] [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18787_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE0RA_1LA1LC_1RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE0LA_1RA1RC_1LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18787_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE0RA_1LA1LC_1RB1LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE0LA_1RA1RC_1LB1RF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
