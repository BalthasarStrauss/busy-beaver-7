(* SBC7_18947.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18947) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18947_00 : ~halts (TM_from_str "1RB0RD_0LC1RG_0LE0RD_1LB0RF_1RF0RD_0RG---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18947_01 : ~halts (TM_from_str "1RB0RD_0LC1RG_0LE0RD_1LB0RF_1RF0RF_0RG---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18947_02 : ~halts (TM_from_str "1RB0RD_0LC1RG_0LE0RD_1LB0RF_1RF1RB_0RG---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18947_03 : ~halts (TM_from_str "1RB0RD_0LC1RG_0LE0RD_1LB0RF_1RF1RG_0RG---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18947_04 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE0RF_1LB1RC_0LE0RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18947_05 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_0RB0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18947_06 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_0RB0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18947_07 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18947_08 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_0RB1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18947_09 : ~halts (TM_from_str "1RB0RD_0RC---_0LD0RF_1LE0RB_0LG1RC_1RE0RD_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18947_10 : ~halts (TM_from_str "1RB0RD_0RC---_0LD0RF_1LE0RB_0LG1RC_1RE0RD_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18947_11 : ~halts (TM_from_str "1RB0RD_0RC---_0LD0RF_1LE0RB_0LG1RC_1RE1RG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18947_12 : ~halts (TM_from_str "1RB0RD_0RC---_0RD1RE_0RE0LG_1LF0LA_1LD0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_0LD1LE_0LE0RG_1RF0RA_1RD0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18947_13 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LA_0LE0LC_1LG0RF_1RE1LF_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RA_0RE0RC_1RG0LF_1LE1RF_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18947_14 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LA_0LE0LC_1LG0RF_1RE1LF_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RA_0RE0RC_1RG0LF_1LE1RF_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
