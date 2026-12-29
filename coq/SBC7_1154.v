(* SBC7_1154.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1154) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1154_00 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LA0RD_1RG0LE_0RF0RB_0LC---_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1154_01 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RA0LD_1RE0LA_0RF0LB_1RC1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1154_02 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RA0LD_1RE0LA_0RF1LB_1RC1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1154_03 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE0LD_0RB0LA_1RB0RF_1RC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1154_04 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE1LD_0LB0RC_0RF0RE_0LA1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1154_05 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE1LD_0LB0RC_1RF0RE_0RD1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1154_06 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE1LD_0LB0RC_1RF0RE_1LC1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1154_07 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE1LD_0LB0RC_1RF0RE_1LD1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1154_08 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE1LD_0LB0RC_1RF0RE_1RB1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1154_09 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE1LD_0LB0RC_1RF0RE_1RG1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1154_10 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RF0LD_0LE0LE_1LC0RB_1RA0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1154_11 : ~halts (TM_from_str "1RB0LA_1LC1LA_0RG1LD_0LE0LB_1RF0RD_1RG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RA_0LG1RD_0RE0RB_1LF0LD_1LG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_1154_12 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RD1LA_---1RE_1RG0LF_1LC0RE_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1154_13 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RA0LD_0LE0RF_1RC0LA_0RG1RE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1154_14 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RA0LD_0LE0RF_1RC0LA_1RC1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
