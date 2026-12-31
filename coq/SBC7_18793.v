(* SBC7_18793.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18793) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_18793_00 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_1LE0RA_0LF0LA_1RB0LA_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18793_01 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RE_1RA0LE_1RG1LF_0RF0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18793_02 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RC_1RE0LC_0LC1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18793_03 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RC_1RE0LC_1LD1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18793_04 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1RE0LC_1LD1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18793_05 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_0LE1LE_0LG0RF_0RG0LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18793_06 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RC0LE_1LD1RC_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18793_07 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RC0LE_1LD1RE_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18793_08 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LE_0LE1RF_1LC1RE_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18793_09 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LE_1LC1RF_1LC1RD_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18793_10 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LE_1LC1RF_1LC1RE_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18793_11 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LE_1LE1LB_0LG0RF_0RA1LD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1LD0RE_1RE1RB_0RG0LF_0LA1RD_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_18793_12 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LF_0RE0RA_1LF1RE_1RA1LF_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18793_13 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RB_1LE0RA_0LA0LF_---0LA_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18793_14 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RB_1LE0RA_0LA0LF_---0LA_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
