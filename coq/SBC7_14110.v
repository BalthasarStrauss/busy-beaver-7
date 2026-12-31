(* SBC7_14110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14110_00 : ~halts (TM_from_str "1RB0LF_0LC0LG_0LA0RD_1RE0LC_1LA1RB_1LD---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0RA0LD_1LE0RC_1RA1LB_1RD---_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14110_01 : ~halts (TM_from_str "1RB0LF_0LC0LG_0LA0RD_1RE0LC_1LA1RB_1LD---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0RA0LD_1LE0RC_1RA1LB_1RD---_1RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14110_02 : ~halts (TM_from_str "1RB0LF_0LC0LG_0LA0RD_1RE0LC_1LA1RG_0RE---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0RA0LD_1LE0RC_1RA1LG_0LE---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14110_03 : ~halts (TM_from_str "1RB0LF_0LC0LG_0LA0RD_1RE0RF_1LA1RB_1LD1LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0RA0LD_1LE0LF_1RA1LB_1RD1RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14110_04 : ~halts (TM_from_str "1RB0LF_0LC0LG_0LA0RD_1RE1RB_1LA1RB_1LD---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0RA0LD_1LE1LB_1RA1LB_1RD---_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14110_05 : ~halts (TM_from_str "1RB0LF_0LC0LG_0RF0RD_1RE1LA_1LA0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0LF0LD_1LE1RA_1RA0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14110_06 : ~halts (TM_from_str "1RB0LF_0LC0LG_0RG0RD_1RE1LA_1LA0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0LG0LD_1LE1RA_1RA0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14110_07 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LD0RD_1RE0RF_1RC1RA_---0LG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1RD0LD_1LE0LF_1LC1LA_---0RG_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D B [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14110_08 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LE0RD_1RE1LB_1LA1RC_1LD---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1RE0LD_1LE1RB_1RA1LC_1RD---_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14110_09 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RB0RD_1RE1LA_1LA0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LB0LD_1LE1RA_1RA0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14110_10 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE0LD_1LC1RD_1RF0RB_0RA0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14110_11 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LB0RF_0RD---_0LC1RE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RB0LF_0LD---_0RC1LE_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14110_12 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LB0RF_0RD0LA_0LC1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RB0LF_0LD0RA_0RC1RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14110_13 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LE0LF_0RA1LB_0LC---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RE0RF_0LA1RB_0RC---_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14110_14 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LE0RB_0RA1LF_0LC---_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RE0LB_0LA1RF_0RC---_0LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
