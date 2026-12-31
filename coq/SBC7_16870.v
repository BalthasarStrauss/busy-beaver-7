(* SBC7_16870.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16870) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16870_00 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RD1LA_0LF0RE_---1RF_0RG0LF_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16870_01 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RD1LA_1LC0RE_---1RF_0RG0LF_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16870_02 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RD1LA_1LC0RE_---1RF_0RG0LF_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16870_03 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RE1LA_0RE0LC_0RF0LG_1LA1RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16870_04 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RE1LA_0RG0LC_0RF---_1LA1RD_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16870_05 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LA_1LC0RE_0RF0LB_0LB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16870_06 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LA_1LC0RE_0RF0LB_0LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16870_07 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LA_1LC0RE_0RF0LD_0LB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16870_08 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LA_1LC0RE_0RF0LD_0LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16870_09 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LA_1LC0RE_0RF0LE_0LB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16870_10 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LA_1LC0RE_0RF0LE_0LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16870_11 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LA_1LE0RE_0RF0LB_0LB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16870_12 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LD_0RE1RG_0RF0LB_0LB0RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16870_13 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LD_0RE1RG_0RF0LB_1LD0RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16870_14 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LD_0RE1RG_0RF0LE_0LB0RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
