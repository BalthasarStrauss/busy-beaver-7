(* SBC7_13793.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13793) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13793_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1LD_1RG1RF_0RB0RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13793_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1LD_1RG1RF_1LA0RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13793_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1LB1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13793_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1LB1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13793_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1LB1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13793_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF0RF_0RA0LG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13793_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13793_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13793_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13793_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF1RG_0LD0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13793_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF1RG_1LA0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_13793_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA0RF_1LB0LE_0RB0RG_1LD---_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_13793_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA0RF_1LB0LE_0RB1RG_1LA1LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13793_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1LE_0RC1LC_0RB0RF_1LC0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C C [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_13793_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1RF_1LB0LE_0RB0RG_1RE---_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.
