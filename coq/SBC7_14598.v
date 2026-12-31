(* SBC7_14598.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14598) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14598_00 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1RE_1LE1RG_0LF1RB_1RC0LC_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14598_01 : ~halts (TM_from_str "1RB0RC_0LA---_1LD1RF_1LE0LD_1RA0LG_1RA1LA_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1RD1LF_1RE0RD_1LA0RG_1LA1RA_1RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14598_02 : ~halts (TM_from_str "1RB0RC_0LA---_1LD1RF_1LE0RG_1RA1RG_0RD1RA_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14598_03 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LE_1LC0RF_0RD1LF_1RA0LG_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14598_04 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_0RE0RA_1LE0LC_0LG1RE_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0RF_0LE0LA_1RE0RC_0RG1LE_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14598_05 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1LE0RF_1LC0LE_1LE1RG_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0RF_1RE0LF_1RC0RE_1RE1LG_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14598_06 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1RC_1LC0RA_1LC0LG_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14598_07 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LG_0RE0RF_1LF1RC_0LC1RA_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14598_08 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RF_1LE1RA_1RD0LF_1LG1RD_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14598_09 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RG_1LE1RA_1RG0LF_0LE1RD_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14598_10 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RG_1LE1RA_1RG0LF_0LE1RD_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14598_11 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RG_1RE1RA_1LF0LE_1RG1LE_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14598_12 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LB_1LE1RG_0LF0LE_1LC1LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RB_1RE1LG_0RF0RE_1RC1RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14598_13 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LB_1LE1RG_1LF0LE_1LC1LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RB_1RE1LG_1RF0RE_1RC1RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14598_14 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF0LA_0LC0RC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF0RA_0RC0LC_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
