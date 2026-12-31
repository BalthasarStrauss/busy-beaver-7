(* SBC7_16549.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16549) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16549_00 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_0RE1LF_1RB0LC_0LE---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RA_0LE1RF_1LB0RC_0RE---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16549_01 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_0RE1LF_1RB0LC_0LE---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RA_0LE1RF_1LB0RC_0RE---_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16549_02 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_0RE1LF_1RB0LC_0LE---_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RA_0LE1RF_1LB0RC_0RE---_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16549_03 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1RB0LC_0RA1LF_0LA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RE1RD_1LB0RC_0LA1RF_0RA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16549_04 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1RB0LC_0RD1LF_0LA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RE1RD_1LB0RC_0LD1RF_0RA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16549_05 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1RB0LC_0RD1LF_0LA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RE1RD_1LB0RC_0LD1RF_0RA1RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16549_06 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1RB1RE_0RA1LF_0LA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RE1RD_1LB1LE_0LA1RF_0RA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16549_07 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RA1LD_0LE0LF_0RF0LG_1LA---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0LA1RD_0RE0RF_0LF0RG_1RA---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16549_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RA1LD_0LE0LF_1RF0LG_0RB---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0LA1RD_0RE0RF_1LF0RG_0LB---_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16549_09 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RA1LD_0LE0LF_1RF0LG_0RB---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0LA1RD_0RE0RF_1LF0RG_0LB---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16549_10 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RA1LD_0LE0LF_1RF0LG_1LG---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0LA1RD_0RE0RF_1LF0RG_1RG---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16549_11 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RA1LD_0LE0LG_1RE1LF_0RD0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0LA1RD_0RE0RG_1LE1RF_0LD0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16549_12 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RA1LD_0LE1LF_1RF0LG_0RB---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0LA1RD_0RE1RF_1LF0RG_0LB---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16549_13 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RC1RD_1LF0RE_1LA0LD_---0LE_0LC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16549_14 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RE0LD_1LA---_1LD0LF_0RA0LC_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0LE0RD_1RA---_1RD0RF_0LA0RC_1LE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
