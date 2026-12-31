(* SBC7_13366.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13366) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13366_00 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1RF_1RE---_0RF0RD_1LG0RA_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13366_01 : ~halts (TM_from_str "1RB0LC_0LA0LF_0RD0LB_1RE0LG_0RF---_1LG1RC_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RF_0LD0RB_1LE0RG_0LF---_1RG1LC_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E G F [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13366_02 : ~halts (TM_from_str "1RB0LC_0LA0LF_0RD1LB_1LE1RE_0RF0RB_1RC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RF_0LD1RB_1RE1LE_0LF0LB_1LC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13366_03 : ~halts (TM_from_str "1RB0LC_0LA0LF_0RD1LF_1LC0RE_1RD1LE_1LB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RF_0LD1RF_1RC0LE_1LD1RE_1RB1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13366_04 : ~halts (TM_from_str "1RB0LC_0LA0LF_1LD0RG_1RE0LF_1LA0RE_1LC0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RF_1RD0LG_1LE0RF_1RA0LE_1RC0LD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13366_05 : ~halts (TM_from_str "1RB0LC_0LA0LF_1RD0LD_1RE1RG_1LF---_0LC0RD_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13366_06 : ~halts (TM_from_str "1RB0LC_0LA0LG_0LD1RE_1RE1LF_0RF0LB_1LC0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0RD1LE_1LE1RF_0LF0RB_1RC0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13366_07 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD---_0RE1LA_1LD1RF_1LD0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD---_0LE1RA_1RD1LF_1RD0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13366_08 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC---_0RG0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC---_0LG0RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13366_09 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC0LC_0RG1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC0RC_0LG1LD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13366_10 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC0RB_0RG1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC0LB_0LG1LD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13366_11 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC0RG_1RD0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC0LG_1LD0LB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13366_12 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC1LB_0RG0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC1RB_0LG0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13366_13 : ~halts (TM_from_str "1RB0LC_0LA0LG_1LD1LB_0RE1LB_0LC1RF_0RG0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_1RD1RB_0LE1RB_0RC1LF_0LG0RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13366_14 : ~halts (TM_from_str "1RB0LC_0LA0LG_1LD1LB_0RE1LB_0LC1RF_0RG1RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_1RD1RB_0LE1RB_0RC1LF_0LG1LB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
