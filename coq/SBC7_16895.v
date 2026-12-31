(* SBC7_16895.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16895) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16895_00 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RD_0RE0LD_1LC1RF_0RC0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16895_01 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16895_02 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16895_03 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16895_04 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RD_0RE0LD_1LF1RG_1LA---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16895_05 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RG_0RE0LD_1LC1RF_0RC0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16895_06 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RG_0RE0LD_1LC1RF_0RC1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16895_07 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RG_0RE0LD_1LC1RF_0RC1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16895_08 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RG_0RE0LD_1LC1RF_0RC1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16895_09 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RG_0RE0LD_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_16895_10 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA1LD_0LF0LC_0RF0RG_1LB0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA1RD_0RF0RC_0LF0LG_1RB0LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16895_11 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA1LE_1LB1LD_1RA0LF_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA1RE_1RB1RD_1LA0RF_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B A [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16895_12 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA1RE_---0LC_1LF1RG_1RE0LC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16895_13 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA1RE_1RF0LC_1LD1RG_---1LC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16895_14 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA1RE_1RF0LC_1LD1RG_---1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
