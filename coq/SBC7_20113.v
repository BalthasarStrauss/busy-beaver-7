(* SBC7_20113.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20113) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_20113_00 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LD0LC_0RE1LA_1RB1RF_1RG---_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [0] [0] [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_20113_01 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LD0RB_0RE0LF_1RC0RE_0LG1RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20113_02 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RA0LD_0RE0LF_0LC0RG_1LC1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20113_03 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RA0LD_0RE0LF_0LC0RG_1LC1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20113_04 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RA0LD_0RE0LF_0LC0RG_1LC1RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20113_05 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RA0LD_0RE0LF_0LC0RG_1LC1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20113_06 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RA0LD_0RE0LF_0LC1RA_1LC0LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20113_07 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RA0LD_0RE0LF_0LC1RA_1LC0LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20113_08 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RA0LD_0RE0LF_0LC1RG_1LC1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20113_09 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RA0LD_0RE0LF_0LC1RG_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20113_10 : ~halts (TM_from_str "1RB1RC_1LC0RE_0LF1LD_0LE0RD_1RF1LB_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_0RF1RD_0RE0LD_1LF1RB_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20113_11 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF0RG_1RB0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20113_12 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF0RG_1RB0LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20113_13 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF0RG_1RB1RB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20113_14 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF0RG_1RB1RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
