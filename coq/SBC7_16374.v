(* SBC7_16374.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16374) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16374_00 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0LE0RB_1RB1LF_0LE1RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16374_01 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0LE0RB_1RB1RF_0LA1LB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16374_02 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0LE0RB_1RB1RF_0LA1LB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16374_03 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0LE0RB_1RB1RF_0LA1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16374_04 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0RD1LE_0LA0RA_0LG0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LG_0LD1RE_0RA0LA_0RG0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16374_05 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0RD1LE_0LA0RA_0LG1LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LG_0LD1RE_0RA0LA_0RG1RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16374_06 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0RD1LE_0LA0RA_0LG1LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LG_0LD1RE_0RA0LA_0RG1RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16374_07 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0RD1LE_0LA0RB_0LD1RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16374_08 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0RD1LE_0LA0RB_0RD1LB_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16374_09 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0RD1LE_0LA0RB_0RD1RG_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16374_10 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_0RE0RB_0LF1LF_0LA1LB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16374_11 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_1LE0RB_0RG1RA_0LA1RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16374_12 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RB_1RE1RA_0LA0LG_1RG0LE_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_16374_13 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RE_1LD0LE_0LA1LE_1LG1LB_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LE_1RD0RE_0RA1RE_1RG1RB_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_16374_14 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RE_1LD0LE_0LA1RG_1LE1LB_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LE_1RD0RE_0RA1LG_1RE1RB_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
