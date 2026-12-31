(* SBC7_19792.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19792) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19792_00 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1LE1LE_0LF0LG_0RA0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1RE1RE_0RF0RG_0LA0LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19792_01 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19792_02 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19792_03 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RE_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LE_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19792_04 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LE_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19792_05 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19792_06 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19792_07 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RF_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LF_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19792_08 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LG_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19792_09 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1RC1LE_0LF0LG_0RA0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1LC1RE_0RF0RG_0LA0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19792_10 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD1LD_1RA0RE_0RG0LB_1RD---_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19792_11 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD1LD_1RA0RE_0RG0LB_1RD---_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19792_12 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD1LD_1RA0RE_0RG0LB_1RD---_1LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19792_13 : ~halts (TM_from_str "1RB1LE_1LC1RF_0RA0LD_1LC0RF_0LC---_1RG1RE_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19792_14 : ~halts (TM_from_str "1RB1LE_1LC1RF_0RA0LD_1LC0RF_0LC---_1RG1RE_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
