(* SBC7_14748.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14748) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14748_00 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LD1RE_0LE0RG_1RF0LB_0RC1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14748_01 : ~halts (TM_from_str "1RB0RD_0RC1LD_1RD0LD_0LE0LG_1RB1LF_1LB0RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RD_1LD0RD_0RE0RG_1LB1RF_1RB0LA_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_14748_02 : ~halts (TM_from_str "1RB0RD_0RC1LE_0RD---_0RE0RF_1LE0LF_0LG0LF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RE_0LD---_0LE0LF_1RE0RF_0RG0RF_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14748_03 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RA_0LE---_1RG0RF_1LE0RB_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14748_04 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RF_0RB---_0LF1RA_1RG0LB_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14748_05 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RF_1RB0LC_---0LF_0RG1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14748_06 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RF_1RB0LC_---0LF_0RG1LA_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14748_07 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RG_0RB---_0LF0RA_0LG0RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G D [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14748_08 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RG_0RB---_0LF0RA_0LG0RE_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14748_09 : ~halts (TM_from_str "1RB0RD_0RC1LE_1RD0RF_0LB1RA_1LF0RG_---1LG_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14748_10 : ~halts (TM_from_str "1RB0RD_0RC1LF_0LD1RG_0RE---_1LF1RA_0LG0RA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14748_11 : ~halts (TM_from_str "1RB0RD_0RC1LF_0LD1RG_0RE---_1LF1RG_0LG0RA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_14748_12 : ~halts (TM_from_str "1RB0RD_0RC1LF_0RD---_0RE0RF_1LE0LF_0LG0LF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RF_0LD---_0LE0LF_1RE0RF_0RG0RF_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14748_13 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD0LE_0LE0RA_1RG1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RF_1RD0RE_0RE0LA_1LG1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14748_14 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD0RD_0LE1LB_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RF_1RD0LD_0RE1RB_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
