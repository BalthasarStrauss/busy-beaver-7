(* SBC7_17084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17084_00 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RG1LD_0LE0LF_0RA0LC_1RE---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_0LG1RD_0RE0RF_0LA0RC_1LE---_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17084_01 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RD1LA_---0RA_0RG0LF_0RA1LB_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17084_02 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RD1LA_---0RA_0RG0LF_0RC1LB_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17084_03 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RD1LA_---0RA_0RG0LF_1RB1LB_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_17084_04 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LG0LD_1RA---_0RA0RF_0LB0RB_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_17084_05 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LG0LD_1RA---_0RA0RF_0LB0RB_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_17084_06 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LG1LD_1RE---_0RA0RF_0LB0RB_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_17084_07 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LG1LD_1RE---_0RA0RF_0LB0RB_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_17084_08 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LG1LD_1RE---_0RA0RF_0LB0RB_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17084_09 : ~halts (TM_from_str "1RB1RE_1LC1LE_0RG0LD_1RA0LA_0LD0RF_---1RC_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17084_10 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RA0LG_0RD0LF_---0RD_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LA0RG_0LD0RF_---0LD_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17084_11 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LG0RD_1RA0LE_1LF0LC_1LD0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RG0LD_1LA0RE_1RF0RC_1RD0LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17084_12 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0RC_1LF0LD_0LG1LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0LC_1RF0RD_0RG1RB_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17084_13 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB1RA_1LG1LF_---0RD_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB1LA_1RG1RF_---0LD_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_17084_14 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RD0LB_1RA0RC_0RG0LF_1LG1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LD0RB_1LA0LC_0LG0RF_1RG1RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.
