(* SBC7_18917.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18917) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18917_00 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LB_1LC0LB_1RG0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18917_01 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LB_1LC0LB_1RG0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18917_02 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LB_1LC0LE_1RG0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18917_03 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LB_1LC0LE_1RG0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18917_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LE_1LC0LB_1RG0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18917_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LE_1LC0LB_1RG0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18917_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LE_1LC0LE_1RG0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18917_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LE_1LC0LE_1RG0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_18917_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE1RD_1LA0LB_1RG0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_18917_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE1RD_1LA0LB_1RG1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18917_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE1RD_1LC0LB_1RG0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18917_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE1RD_1LC0LB_1RG0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18917_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE1RD_1LC0LE_1RG0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100100 d1=101001 d1a=101 *)
Lemma sbc7_18917_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RF0LD_1LE0LB_1LC1LA_1RG0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F F [0] [0] [1;0;1] [0] [1;0;0;1;0;0] [1;0;1;0;0;1] [1;1;0;1;0;0] [1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100100 d1=101001 d1a=101 *)
Lemma sbc7_18917_14 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RF0LD_1LE0LE_1LC1LA_1RG0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F F [0] [0] [1;0;1] [0] [1;0;0;1;0;0] [1;0;1;0;0;1] [1;1;0;1;0;0] [1;0;1] [0;1;0;0] 15000%N. Qed.
