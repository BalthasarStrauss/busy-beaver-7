(* SBC7_13358.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13358) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13358_00 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LE_1LE1RF_0LF0RG_1RC0RB_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13358_01 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LE_1LE1RG_0LF0RC_1RC1RB_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13358_02 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LE_1RA1RG_1LF0LC_1RD0RC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13358_03 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LF_0LE1RF_1RD1LC_0RG0LG_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0LD1RF_0RE1LF_1LD1RC_0LG0RG_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13358_04 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LF_1LE1RG_1RC0RB_0LE0RC_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13358_05 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LF_1LE1RG_1RC0RB_0LE0RC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13358_06 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LF_1LE1RG_1RC1RB_0LE0RC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13358_07 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LF_1RE0RA_1RA0RD_0LG1LF_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13358_08 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LG_1LE1RF_0LF0RC_1RC0RB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13358_09 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LG_1LE1RF_0LF0RC_1RC0RB_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13358_10 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LG_1LE1RF_0LF0RC_1RC0RB_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13358_11 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LG_1LE1RF_0LF0RC_1RC1RB_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_13358_12 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LG_1RE0RA_1RF0LC_1LE1RC_1LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F C A [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13358_13 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1RB_1LE1RG_0LF0RC_1RC0LC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13358_14 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1RB_1LE1RG_0LF0RC_1RC1RB_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
