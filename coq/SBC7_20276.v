(* SBC7_20276.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20276) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_00 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE1LC_1RA0RC_0RE0RA_0LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_01 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE1LC_1RA0RC_0RE0RA_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20276_02 : ~halts (TM_from_str "1RB1RF_0LC---_1LB1LD_1LE0LE_0LF0RA_1RG0LA_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1RB1RD_1RE0RE_0RF0LA_1LG0RA_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_03 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1LE0LB_1RA0RG_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_04 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1LD_1LE0LB_1RA0RC_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20276_05 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1RC_1RE0LC_1RG0RF_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20276_06 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_0RE0LC_1RA0RF_1RG0LA_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [1] [0;0] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_07 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_1LE0LB_1RA0RG_0RE0RA_0LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_08 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LB_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_09 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LB_1RA0RC_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_10 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LB_1RA0RC_0RE0RA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_11 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LB_1RA0RC_0RE0RA_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_12 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LC_1RA0RC_0RE0RA_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_13 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LG_1RA0RC_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20276_14 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LG_1RA0RC_1RE0RA_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
