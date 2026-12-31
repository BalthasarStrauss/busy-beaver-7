(* SBC7_15345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15345_00 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RG_1LB0RE_0RF0LA_1LA0RC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15345_01 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RG_1LE---_0RA1LF_0LA1RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15345_02 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD0LC_1RE0RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15345_03 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD0LC_1RE1RC_1LB0RG_0LG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15345_04 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD0LC_1RE1RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15345_05 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1LB0RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15345_06 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1LB1RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15345_07 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1RE0RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15345_08 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1RE1RC_1LB0RG_0LG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15345_09 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RE_1RE1RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15345_10 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LC1RD_0RB1RE_1RF0LA_1LE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15345_11 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LC1RD_0RB1RE_1RF0LA_1LG---_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15345_12 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LC1RD_0RB1RE_1RG0LA_1LE---_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15345_13 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD1RE_0LC1LE_0RB1RG_1LG---_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15345_14 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD1RG_0LE0RB_1RB1LA_---0RC_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
