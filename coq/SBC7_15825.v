(* SBC7_15825.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15825) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15825_00 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LD0RF_1LB0RE_0RC0LD_1RD---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15825_01 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LD0RF_1LB0RE_0RC0LE_1RD---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15825_02 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD0LF_1LE1LB_0LA1RF_0LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD0RF_1RE1RB_0RA1LF_0RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15825_03 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD0RB_0LE0LF_1LA0LC_1LE---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD0LB_0RE0RF_1RA0RC_1RE---_1LB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15825_04 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD1LF_1LE0RF_0LA0LC_0LB1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD1RF_1RE0LF_0RA0RC_0RB1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15825_05 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_0RB1LB_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_0LB1RB_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15825_06 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_0RC0RB_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_0LC0LB_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15825_07 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_0RC0RG_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_0LC0LG_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15825_08 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_0RC1LB_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_0LC1RB_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15825_09 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_0RC1LB_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_0LC1RB_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15825_10 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_0RC1LE_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_0LC1RE_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15825_11 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_0RC1LE_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_0LC1RE_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15825_12 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_1LC0RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_1RC0LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15825_13 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_1LG1LB_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_1RG1RB_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15825_14 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_---0LE_1LF0LG_1LG1LC_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_---0RE_1RF0RG_1RG1RC_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
