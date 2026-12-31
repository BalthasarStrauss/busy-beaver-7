(* SBC7_16646.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16646) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16646_00 : ~halts (TM_from_str "1RB1RB_1RC---_0LD0RF_1LE1RD_0RE0LF_1RG0LD_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16646_01 : ~halts (TM_from_str "1RB1RB_1RC---_0RD0LA_1LD1LE_0LG0LF_1LE0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_0LD0RA_1RD1RE_0RG0RF_1RE0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16646_02 : ~halts (TM_from_str "1RB1RB_1RC---_0RD0RB_1LE0RA_0LF0RC_1RB0LG_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16646_03 : ~halts (TM_from_str "1RB1RB_1RC---_0RD0RB_1LE0RA_0LF0RC_1RB0LG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16646_04 : ~halts (TM_from_str "1RB1RB_1RC---_0RD0RF_1LE0RF_0LF0LE_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_0LD0LF_1RE0LF_0RF0RE_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16646_05 : ~halts (TM_from_str "1RB1RB_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG1RD_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16646_06 : ~halts (TM_from_str "1RB1RB_1RC---_1LD0RE_0RF0LE_1RG0LF_1LD1RF_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B E [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16646_07 : ~halts (TM_from_str "1RB1RB_1RC---_1LD1RE_1RA0LC_1LD0RF_1RC1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16646_08 : ~halts (TM_from_str "1RB1RB_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16646_09 : ~halts (TM_from_str "1RB1RB_1RC0LB_0RD0RG_1LE1RF_1LB0RC_---0RE_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16646_10 : ~halts (TM_from_str "1RB1RB_1RC0LB_1LD1RF_1LB1RE_---0RC_0RG0LC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16646_11 : ~halts (TM_from_str "1RB1RB_1RC0LB_1LD1RF_1LB1RE_0RE0RC_---0RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16646_12 : ~halts (TM_from_str "1RB1RB_1RC0LB_1LD1RF_1LB1RE_0RG0RC_---0LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16646_13 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16646_14 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
