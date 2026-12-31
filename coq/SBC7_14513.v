(* SBC7_14513.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14513) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14513_00 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1LA1LG_0RA0LF_0RA1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_1RA1RG_0LA0RF_0LA1RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_01 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LB_0RD0RF_0RG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_02 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LB_0RG0RF_1RA---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_03 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LB_0RG0RF_1RA---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_04 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LB_0RG0RF_1RA---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_05 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LE_0RD0RF_1RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_06 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LF_0RG0RC_0RD---_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14513_07 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LF_0RG0RC_0RD---_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_08 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LF_0RG0RC_0RD---_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_09 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LF_0RG0RC_0RD---_1RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_10 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0RC_0RF0RC_0RG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_11 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0RC_0RF0RC_1RG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0RC_0RG0RF_1RA---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_13 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LE_0RF0RC_0RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14513_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LE_0RF0RC_0RG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
