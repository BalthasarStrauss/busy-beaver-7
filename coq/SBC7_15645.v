(* SBC7_15645.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15645) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15645_00 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RE1RD_1LA0RE_0RB0LF_0LC1LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15645_01 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RE1RD_1LA0RE_0RB0LF_1LA1LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15645_02 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RF1RD_1LA0RE_0RB0LD_---1LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15645_03 : ~halts (TM_from_str "1RB1LC_1LC1LD_0LE0RD_1RG0RB_0LF0RD_1LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RD_0RE0LD_1LG0LB_0RF0LD_1RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15645_04 : ~halts (TM_from_str "1RB1LC_1LC1LD_1LF1LA_---1RE_1RB0RD_1RE0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RD_1RF1RA_---1LE_1LB0LD_1LE0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15645_05 : ~halts (TM_from_str "1RB1LC_1LC1LD_1RD0LD_1LE0RA_1LC0LF_0LG1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RD_1LD0RD_1RE0LA_1RC0RF_0RG1LE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15645_06 : ~halts (TM_from_str "1RB1LC_1LC1LD_1RD1LD_1LE0RA_0LB0LF_1LG0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RD_1LD1RD_1RE0LA_0RB0RF_1RG0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15645_07 : ~halts (TM_from_str "1RB1LC_1LC1LD_1RF1LD_0RE0LD_1RG0LB_---0RA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [1;0] [0] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15645_08 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LD0RA_1RA0LA_0LC0RF_---1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15645_09 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LD0RA_1RA0LA_0LD0RF_---1RG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15645_10 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LD0RA_1RE0LA_1RB0RF_---1RG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15645_11 : ~halts (TM_from_str "1RB1LC_1LC1LF_0LD0RC_1RE1LA_0RB0LG_0RC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RF_0RD0LC_1LE1RA_0LB0RG_0LC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15645_12 : ~halts (TM_from_str "1RB1LC_1LC1LF_0LD0RC_1RE1LA_0RB0LG_1RA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RF_0RD0LC_1LE1RA_0LB0RG_1LA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15645_13 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RF1LD_1LE0LG_0LF0LD_1LC0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RF_1LF1RD_1RE0RG_0RF0RD_1RC0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15645_14 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RF1LD_1LE1LG_0LB0LD_0RF0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RF_1LF1RD_1RE1RG_0RB0RD_0LF0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
