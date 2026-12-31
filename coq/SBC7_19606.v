(* SBC7_19606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19606_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB0LG_1LF0RA_0RE0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19606_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB0LG_1LF0RA_0RE0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19606_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB0LG_1RG0RA_0RE0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19606_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LF_0LB0RA_0RE0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19606_04 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LG_0LB0RA_0RE0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19606_05 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LG_0RD0RA_0RD0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19606_06 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LG_1LA0RA_0RD0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19606_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LG_1LC0RA_0RD0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19606_08 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LG_1LD0RA_0RD0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19606_09 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LG_1LF0RA_0RD0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_19606_10 : ~halts (TM_from_str "1RB1LD_1LC1RG_---1RA_1LE0LE_1RF0LG_0LC1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19606_11 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LE0RA_0LE0RF_1RF0LA_0RB---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19606_12 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LE0RA_0LE0RF_1RF0LA_0RB---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19606_13 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LE0RA_0LE0RF_1RF0LA_0RB---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19606_14 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LE0RA_0LE0RF_1RF0LA_0RB---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
