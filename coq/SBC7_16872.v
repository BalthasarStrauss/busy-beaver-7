(* SBC7_16872.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16872) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16872_00 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RA_1LB0LA_1LB0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LA_1RB0RA_1RB0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16872_01 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RE_1LB0LA_1LB0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LE_1RB0RA_1RB0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16872_02 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RE_1LB0LA_1LB0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LE_1RB0RA_1RB0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16872_03 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RE_1LB0LA_1LB0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LE_1RB0RA_1RB0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16872_04 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RE_1LB0LA_1LB0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LE_1RB0RA_1RB0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16872_05 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RE_1LB0LA_1LB0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LE_1RB0RA_1RB0RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16872_06 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_0LE---_1RF1RE_0RC1RG_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16872_07 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_0LE---_1RF1RE_0RC1RG_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16872_08 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE---_1LC0RC_0LF1RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16872_09 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LE1RD_0RF0RB_1LD1LF_0LB0RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16872_10 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LF0RD_0RB0LE_0LC0RF_1RD1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RG_0RF0LD_0LB0RE_0RC0LF_1LD1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16872_11 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LF1RA_1RE0LE_0RC1RF_0LD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16872_12 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_1LE---_1LB0RF_1RG1RF_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16872_13 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_1LE---_1RG0RF_0RG1RE_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16872_14 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_1RE---_1RF0LF_0RC0RD_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
