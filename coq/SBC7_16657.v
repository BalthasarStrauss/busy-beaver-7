(* SBC7_16657.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16657) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16657_00 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1RF_1RF1LE_1RD0LF_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1LF_1LF1RE_1LD0RF_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16657_01 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1RG_1RF1LE_1LC0RC_0LC0LB_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1LG_1LF1RE_1RC0LC_0RC0RB_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16657_02 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1RG_1RF1LE_1LC0RC_0RE0LB_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1LG_1LF1RE_1RC0LC_0LE0RB_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16657_03 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF1RB_1RB1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF1LB_1LB1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16657_04 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE1RC_0LF0RA_1RC1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE1LC_0RF0LA_1LC1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16657_05 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RA_1RE0RF_1RF1RC_0LF1LG_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16657_06 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RA_1RE0RG_1LF1RC_1LD0LG_0LG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16657_07 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RF_0LE0LB_1LF1LG_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16657_08 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RF_0LE0LB_1LF1RB_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16657_09 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RF_0LE0LD_1LF1RC_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16657_10 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RF_0LE0LE_1LF0RB_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16657_11 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RF_0RE0RC_0LF1RG_1LE0LG_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16657_12 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RG_1LE0LD_0LF1LE_1RF1RC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16657_13 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RG_1RE0LF_0LD1RG_1LD1RF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16657_14 : ~halts (TM_from_str "1RB1RC_0LA---_0RD1LF_1RE0RE_0LC1RF_0LG0RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
