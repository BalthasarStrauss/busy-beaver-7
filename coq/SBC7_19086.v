(* SBC7_19086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19086_00 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD1RE_0LE0RA_1RF0LB_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19086_01 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD1RG_1LE---_1LB0RB_0LD1RB_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RF_1RD1LG_1RE---_1RB0LB_0RD1LB_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19086_02 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD1LE_0RE0LB_1LF1LG_0LC1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD1RE_0LE0RB_1RF1RG_0RC1LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19086_03 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD1RA_0LE---_1RG1RF_1LE1LB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19086_04 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD1RA_1LE---_1RG0LF_1LE1LB_1LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19086_05 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD1RA_1LE---_1RG1RF_1LE1LB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19086_06 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD1RA_1RE---_1LB0RE_1LG1LB_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19086_07 : ~halts (TM_from_str "1RB0RF_0RC0LG_0LD0RG_1LE---_1RC1LF_0RC0RB_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19086_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1RA_1LE1RD_1RC0LD_0LF0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19086_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1RA_1RC0LE_1LD1RE_0LF0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19086_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_0LD1LE_1LF0LG_0LG0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_0RD1RE_1RF0RG_0RG0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19086_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_0LD1LE_1LF0LG_1RD0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_0RD1RE_1RF0RG_1LD0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19086_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0LG_1RE1LE_1LB0RD_1LE0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0RG_1LE1RE_1RB0LD_1RE0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_19086_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1RG0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19086_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1LE_0LC---_1LF0LG_1RC0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1RE_0RC---_1RF0RG_1LC0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
