(* SBC7_18236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18236_00 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LE0LD_1RE0LA_0RF0RB_0LA1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18236_01 : ~halts (TM_from_str "1RB0LA_1LC1LC_0RE0LD_1RE0LA_0RF0LG_1LA1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_18236_02 : ~halts (TM_from_str "1RB0LA_1LC1RC_1RF1LD_0RE0LE_0LG1LA_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_18236_03 : ~halts (TM_from_str "1RB0LA_1LC1RC_1RF1LD_1RB0LE_0LG1LA_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_18236_04 : ~halts (TM_from_str "1RB0LA_1LC1RC_1RF1LD_1RD0LE_0LG1LA_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18236_05 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LD0LD_1RE0LA_0RB0LF_---0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18236_06 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LD0LD_1RE0LA_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18236_07 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LD0LD_1RE0LA_0RB0LF_0RG0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18236_08 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LD0LD_1RE0LA_0RB0RF_0LF0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18236_09 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LD0LD_1RE0LA_0RB1LF_---0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18236_10 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LD0LD_1RE0LA_0RB1LF_0RB0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18236_11 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LF0LD_1RE0LA_0RB0LG_0RE0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18236_12 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LF0LD_1RE0LA_0RB0LG_0RE0LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18236_13 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LF0LD_1RE0LA_0RB0LG_0RE1LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18236_14 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RA0LD_1RE0LA_0RB0LF_---0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
