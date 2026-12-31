(* SBC7_19544.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19544) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19544_00 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0RF_0RD1LE_0LA0LB_---0RG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD0LF_0LD1RE_0RA0RB_---0LG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19544_01 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD1LD_1LE0RF_0LA0LG_0LA0LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_0LD1RD_1RE0LF_0RA0RG_0RA0RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19544_02 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD1LD_1LE0RF_0LA0LG_0LA0LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_0LD1RD_1RE0LF_0RA0RG_0RA0RF_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19544_03 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LA1RD_0LB0LE_0LC0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RA1LD_0RB0RE_0RC0RF_1RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19544_04 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LB1RD_1RE0RC_1RF0LG_0LE---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19544_05 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD1LD_1LE0RF_0LA0LG_0LA0LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LB_0LD1RD_1RE0LF_0RA0RG_0RA0RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19544_06 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19544_07 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LD0RF_1LA0LE_---1LF_0LA0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LC_1RD0LF_1RA0RE_---1RF_0RA0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19544_08 : ~halts (TM_from_str "1RB1LC_1RC0RC_1RD0LE_1LC0RF_0LA1RD_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19544_09 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LA1LB_0LD1RE_0RG0RF_1LE---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19544_10 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LB0LG_0RE1RD_1LF1LC_1LA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RB0RG_0LE1LD_1RF1RC_1RA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19544_11 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD0RB_1RE0LE_0RG1RF_0LA---_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19544_12 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD---_1RE1LD_0LG0RA_0RE0LB_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19544_13 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD---_1RE1LD_0RG0RA_0RE0LD_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19544_14 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0LD_1LA1RE_0RC0RA_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
