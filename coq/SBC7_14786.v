(* SBC7_14786.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14786) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14786_00 : ~halts (TM_from_str "1RB0RD_1RC0LC_0RD1LE_1LE1RB_0LB0RF_0RA0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14786_01 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LA0RF_1LB0LE_0LD1LC_0RG---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_1RA0LF_1RB0RE_0RD1RC_0LG---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14786_02 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LA0RF_1LB0LE_0LD1LF_0RG---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_1RA0LF_1RB0RE_0RD1RF_0LG---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14786_03 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LA1RF_1LB0LE_0LD0RG_1LE1LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_1RA1LF_1RB0RE_0RD0LG_1RE1RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14786_04 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD0RA_0LF1LE_1LF0RB_1RG1RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14786_05 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD0RA_1LF1LE_1LG0RB_1RF1RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14786_06 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD0RA_1LF1LE_1LG0RB_1RG1RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14786_07 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD0RE_0LB0LA_1RF1RC_0RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=11 *)
Lemma sbc7_14786_08 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LA0RE_1LB1LC_1RF0LD_1RD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14786_09 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_0RG1LE_0LF0RA_1RD0RC_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14786_10 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_1RA1RE_0LF0LA_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14786_11 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14786_12 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14786_13 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14786_14 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LB---_1RA1RE_0LF0LA_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
