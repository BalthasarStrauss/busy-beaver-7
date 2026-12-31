(* SBC7_18682.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18682) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18682_00 : ~halts (TM_from_str "1RB0LF_0RC---_1LB1RD_0RE0LA_1LF0RF_0LG1LB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RB1LD_0LE0RA_1RF0LF_0RG1RB_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18682_01 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1RE0LA_0RF1RF_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1LE0RA_0LF1LF_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18682_02 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_0LE0LB_1RB1LC_1RG0RD_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_0RE0RB_1LB1RC_1LG0LD_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18682_03 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_0RE0LA_1LF1LB_0LG1RD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_0LE0RA_1RF1RB_0RG1LD_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18682_04 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1RE1LG_0RG0LA_0LD1RE_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1LE1RG_0LG0RA_0RD1LE_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18682_05 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0LE---_0RG0LF_0RC1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18682_06 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0LE0LE_0RG0LF_1RC1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18682_07 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0LE0RF_0RG0LF_1RC1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18682_08 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0RE0LA_0RG0LF_1RC1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18682_09 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0RE0RF_0RG0LF_1RC1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18682_10 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_1RC0LG_1RF1RA_0RD0RE_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18682_11 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_1RC0LG_1RF1RA_0RD0RE_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18682_12 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_1RE1LG_0RG0LA_0LD1LB_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LE_1LE1RG_0LG0RA_0RD1RB_1RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18682_13 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC1LD_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18682_14 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_0RD1LE_0LA0RB_0RC1LE_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
