(* SBC7_20372.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20372) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20372_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_1LC---_1LC1RF_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20372_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0RE_1RE0LF_0LD1RA_1LD1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20372_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1LF_0LE1RA_1LC0LE_0RE1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20372_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1LF_1LE0RB_1LC0LD_0RE0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20372_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1LF_1LE0RB_1LC0LD_0RE0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20372_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1LF_1LE0RB_1LC0LD_1RC0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20372_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1LG_1LE1LD_1RF0LD_---1RA_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20372_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1RA_0LE---_1RC0LF_1LE1LF_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20372_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1RA_0LE---_1RC0LF_1LE1RF_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20372_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1RE_1LE0LG_0LB0LF_1LD---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD1LE_1RE0RG_0RB0RF_1RD---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20372_10 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RA_1RE---_1LF0LC_1RC0LE_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20372_11 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RA_1RE---_1LF0LC_1RC0LE_1LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20372_12 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RA_1RE1LG_1LF0LF_1RC0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20372_13 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RA_1RE1RF_1LF0LC_1RC0LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20372_14 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE0LE_1LF0LC_1RC0LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
