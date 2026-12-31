(* SBC7_20274.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20274) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_00 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RC_0RE0RA_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_01 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RC_0RE0RA_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_02 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RG_0RE0RA_0LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RG_0RE0RA_1LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_04 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RC_0RE0RA_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_05 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RC_0RE0RA_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_06 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RC_0RE0RA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_07 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RC_1RE0RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_08 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RG_0RE0RA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20274_09 : ~halts (TM_from_str "1RB1RF_0LC---_0RA0LD_0RE1LC_1LF1RE_0LG0RD_1RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20274_10 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_0LE0LF_1RC0LC_0RG0RC_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_11 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_1LE0LE_1LF1LD_1LG0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0LA1RD_1RE0RE_1RF1RD_1RG0LA_1RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_12 : ~halts (TM_from_str "1RB1RF_0LC---_0RC1LD_1LE0LB_1RA0RG_0RE0RA_0LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20274_13 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LC_1LE1LF_1LC0RA_1RE0RG_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20274_14 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA0RC_0RG0RA_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
