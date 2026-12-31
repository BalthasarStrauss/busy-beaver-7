(* SBC7_20126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20126_00 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RF_0LE0LE_0LF0RG_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=1 *)
Lemma sbc7_20126_01 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RF_1RE0RA_1LE0LF_0LA0LG_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20126_02 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RG_1LE0LF_0RD1LE_0LG0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20126_03 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RG_1LE1RF_0LF1LA_1RC0LC_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20126_04 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RA_0LE1RD_0RB1RF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LA_0RE1LD_0LB1LF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20126_05 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RA_0LE1RD_1RG1RF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LA_0RE1LD_1LG1LF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20126_06 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RA_1LE1RD_0RA1LF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LA_1RE1LD_0LA1RF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20126_07 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RE_0RA0LE_1RG1LF_0RF0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20126_08 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RE_0RB0LE_0RG0LF_1RD0LA_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20126_09 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RF_1RE1LD_1LG0LF_0LD1LE_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LF_1LE1RD_1RG0RF_0RD1RE_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20126_10 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RD_0RF0LE_0LG1LD_1RC0RB_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20126_11 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RF_1RA0LE_0LD1RC_0RD0RG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20126_12 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RA_1LE0LA_1LG1LF_1LE0LE_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LA_1RE0RA_1RG1RF_1RE0RE_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20126_13 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RA_1LE1RD_1LG1LF_1LE0LE_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LA_1RE1LD_1RG1RF_1RE0RE_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20126_14 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD1RF_1LB1RE_---0RC_0LB0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.
