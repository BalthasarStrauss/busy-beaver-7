(* SBC7_13334.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13334) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13334_00 : ~halts (TM_from_str "1RB0LB_1LC1RD_---0LD_0RE1LE_0LF0RA_1RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13334_01 : ~halts (TM_from_str "1RB0LB_1LC1RD_---0LD_0RE1LE_0LF0RA_1RA1LG_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13334_02 : ~halts (TM_from_str "1RB0LB_1LC1RD_---0LD_0RE1LE_0LF0RA_1RG0LG_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13334_03 : ~halts (TM_from_str "1RB0LB_1LC1RD_---0LD_0RE1LE_0LF0RA_1RG1LG_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13334_04 : ~halts (TM_from_str "1RB0LB_1LC1RD_---0LD_0RE1LE_1LF0RA_0RF1LG_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13334_05 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_0RE1RB_0LF0RG_1RG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13334_06 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_0RE1RE_0LF0RG_1RG1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13334_07 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE0RF_0RB0LF_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13334_08 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LD_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13334_09 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LE_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13334_10 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LF_0LB0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13334_11 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LG_0LA---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13334_12 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LG_0LA---_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13334_13 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE1RF_0RB1LG_1LC---_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13334_14 : ~halts (TM_from_str "1RB0LB_1LC1RD_0RF0LD_0LE---_1LA0RC_0LG0LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LD_0LF0RD_0RE---_1RA0LC_0RG0RF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
