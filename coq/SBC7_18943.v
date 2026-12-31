(* SBC7_18943.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18943) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_18943_00 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LD1LC_1RE1LD_0RF0LE_1RA0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_18943_01 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LD1LC_1RE1LD_0RF0LE_1RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_18943_02 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LE1LD_1LB1RA_1LF---_1RG1RA_0LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;1;0;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18943_03 : ~halts (TM_from_str "1RB0RD_0LC0RG_0RD1LC_1LE1RA_0LF---_1RC0LC_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18943_04 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RD0LD_0RE0RF_1LB1RC_0LE---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18943_05 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RD0LD_0RE0RF_1LB1RC_0LE---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_18943_06 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RD1RC_1LE1LF_0LB1LA_0LD---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LG_1LD1LC_1RE1RF_0RB1RA_0RD---_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18943_07 : ~halts (TM_from_str "1RB0RD_0LC1LA_1RA1LB_0LD1RE_0RF0RG_1LB0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18943_08 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_0RE---_0LA1RF_0RG0RA_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18943_09 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_0RE---_0LA1RF_0RG0RA_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18943_10 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_0RE0LG_1RA1RF_0RA1RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18943_11 : ~halts (TM_from_str "1RB0RD_0LC1LC_1RD1LB_0RE0LG_1RA1RF_0RA---_1LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18943_12 : ~halts (TM_from_str "1RB0RD_0LC1LD_1LE0RD_1LB1RF_1RD0LC_0RG0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18943_13 : ~halts (TM_from_str "1RB0RD_0LC1LD_1LE0RD_1LB1RF_1RD0LC_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18943_14 : ~halts (TM_from_str "1RB0RD_0LC1LD_1LE0RD_1LB1RF_1RD0LC_1RG0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
