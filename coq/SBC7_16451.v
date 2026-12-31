(* SBC7_16451.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16451) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16451_00 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LE_1LE0RD_0LA0RE_0LG0LB_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD1RE_1RE0LD_0RA0LE_0RG0RB_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16451_01 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LE_1LE0RD_0LA0RE_0LG1LB_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD1RE_1RE0LD_0RA0LE_0RG1RB_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16451_02 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LG_0LA0RE_1LD0LC_1LD0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD1RG_0RA0LE_1RD0RC_1RD0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16451_03 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1LG_0LA0RE_1LD0LC_1LD1LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD1RG_0RA0LE_1RD0RC_1RD1RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16451_04 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1RG_0LE1RD_1RA0RF_1LC0LG_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16451_05 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1RG_0LE1RD_1RA0RF_1LC1RC_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_16451_06 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LD_1LE0RE_0LA0RG_0LD0RE_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16451_07 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE0RG_0LA0RG_0LC1LB_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE0LG_0RA0LG_0RC1RB_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_16451_08 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LF_1LE0RE_0LA0RG_0LD0RE_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16451_09 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LG_1LE0RE_0LA1RG_0LG0RC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [0] [0] [0;1] [0] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16451_10 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RB_1RE1RA_0LA0RF_0LE1LG_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_16451_11 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1LE0LA_0LA0RE_1LD0LD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0LG_1RE0RA_0RA0LE_1RD0RD_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A D [0] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_16451_12 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1LE0RE_0LA0RG_0LD0RC_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16451_13 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1RE1RA_0LA0LA_0LE1RE_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16451_14 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LG_1RE1RA_0LA0RF_0LE0LC_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
