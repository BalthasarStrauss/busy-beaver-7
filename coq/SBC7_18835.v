(* SBC7_18835.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18835) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_18835_00 : ~halts (TM_from_str "1RB0RA_1LC1RE_0RE0LD_1LB0LF_1RD1LA_0LG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_0LE0RD_1RB0RF_1LD1RA_0RG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18835_01 : ~halts (TM_from_str "1RB0RA_1LC1RE_0RF1LD_1RD1LE_0RG0LB_---1LG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_18835_02 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA0LD_1LB0LF_1RD1LA_0LG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1LA0RD_1RB0RF_1LD1RA_0RG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_18835_03 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA0LD_1LE1LF_1RD1RG_---1LC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18835_04 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LB_0RG0RF_1RA---_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18835_05 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LF_0RG0RC_0RD---_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18835_06 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LF_0RG0RC_0RD---_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18835_07 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LF_0RG0RC_1LC---_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18835_08 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0RC_0RG0RF_1RA---_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18835_09 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0RC_0RG1RF_0LD---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18835_10 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0RC_0RG1RF_0LD---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18835_11 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LE_0RF0RC_0RA1RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18835_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LE_0RF0RC_0RG0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18835_13 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LE_0RF0RC_0RG0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B A [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18835_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LE_0RF0RC_0RG0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
