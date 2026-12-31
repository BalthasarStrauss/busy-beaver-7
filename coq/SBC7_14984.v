(* SBC7_14984.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14984) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14984_00 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RF0LD_1LE---_1RB0LB_1LG1LE_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_1LF0RD_1RE---_1LB0RB_1RG1RE_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14984_01 : ~halts (TM_from_str "1RB0RF_0LC1RG_0LE1RD_1LE---_1RF0LC_1RA0LG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14984_02 : ~halts (TM_from_str "1RB0RF_0LC1RG_0RD1LC_0LE0LB_1RF---_1RA1RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14984_03 : ~halts (TM_from_str "1RB0RF_0LC1RG_0RF0LD_0LE---_1RC1LB_1LD1LG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_0LF0RD_0RE---_1LC1RB_1RD1RG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14984_04 : ~halts (TM_from_str "1RB0RF_0LC1RG_0RG1RD_0LE0RC_1RF0RF_1LB---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14984_05 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LF1RD_0LE---_1RA1RC_0LG0LC_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14984_06 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RF0RD_0LE0RA_1LB1RC_0RE1LD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14984_07 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0LA_1LE0LB_1RA0LF_0RG0RE_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RD0RA_1RE0RB_1LA0RF_0LG0LE_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14984_08 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0LB_1LE1RG_1RA1LC_1RD1LC_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14984_09 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0RC_1RE1LG_1RF0LC_1LA1LC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RD0LC_1LE1RG_1LF0RC_1RA1RC_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14984_10 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1LE_1LE0LB_1RA0LF_1LD1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RD1RE_1RE0RB_1LA0RF_1RD1LG_0RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14984_11 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1LF_1LE0LB_1RA0LF_0RG0RE_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RD1RF_1RE0RB_1LA0RF_0LG0LE_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14984_12 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1RA_1RE1LF_1LC1LA_0LG1RE_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RD1LA_1LE1RF_1RC1RA_0RG1LE_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14984_13 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RB_1LE1RA_0LF1RE_0LG0RE_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14984_14 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RE_1LE1RF_0LF1RA_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
