(* SBC7_15009.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15009) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15009_00 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15009_01 : ~halts (TM_from_str "1RB0RF_0RC1RE_0RD---_1LA0RG_1LF0RB_0RG1LD_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15009_02 : ~halts (TM_from_str "1RB0RF_0RC1RE_0RD---_1LA0RG_1LF0RB_0RG1LD_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15009_03 : ~halts (TM_from_str "1RB0RF_0RC1RE_0RD---_1LA0RG_1LF0RB_0RG1LD_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15009_04 : ~halts (TM_from_str "1RB0RF_0RC1RE_0RD---_1LA0RG_1LF0RB_0RG1LD_1LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15009_05 : ~halts (TM_from_str "1RB0RF_0RC1RE_1RD0LD_1LE1RF_0LG0RA_1LB---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15009_06 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD---_1LE1RD_1RB0LD_1LB1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15009_07 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD---_1LE1RD_1RB0LD_1RG1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15009_08 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD---_1LE1RE_1LA0LB_0RG0RA_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15009_09 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD---_1LE1RD_1RB0LD_1RG1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15009_10 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD1LF_0LE---_0LF0LD_1RG1LC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RD1RF_0RE---_0RF0RD_1LG1RC_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15009_11 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD1RA_0LE1LG_1RB1LD_0LD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15009_12 : ~halts (TM_from_str "1RB0RF_0RC1RG_0LD---_1LE1RD_1RA0LD_1LA1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15009_13 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB1RD_0LE---_1LA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15009_14 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD---_1LE1RD_1RA0LD_1LA1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
