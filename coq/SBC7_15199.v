(* SBC7_15199.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15199) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15199_00 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_1LC1LE_1RE0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15199_01 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF1RD_1RB1LE_1RE0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15199_02 : ~halts (TM_from_str "1RB0RG_1LC1RD_---0RD_1RG1LE_0LF0LC_0LD1LB_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_15199_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LB0LD_0RE1LE_0LF0RA_1RA1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15199_04 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0LB_1RE0LE_0RB1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15199_05 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0LB_1RE0LE_0RB1LF_0RD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15199_06 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0LD_1RE0LE_0RB1LF_0RD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15199_07 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0LD_1RE0LE_0RB1RF_0LG---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15199_08 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0LD_1RE1RF_0RB1LA_0LA---_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15199_09 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0RB_1RE0LE_0RB1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15199_10 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0RB_1RE0LE_0RB1LF_0RD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15199_11 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0RC_1RE0LE_0RB1LF_0RD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15199_12 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0RD_1RE0LE_0RB1LF_0RD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15199_13 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0RD_1RE0LE_0RB1RF_0LG---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15199_14 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1LA_1RE0LE_0RB1LF_0RD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
