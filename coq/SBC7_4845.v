(* SBC7_4845.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4845) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4845_00 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RG0RF_1RA---_0LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4845_01 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RG0RF_1RA---_0LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4845_02 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RG0RF_1RA---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4845_03 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RG0RF_1RA---_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4845_04 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RG0RF_1RA---_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4845_05 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RG0RF_1RA---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4845_06 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RG0RF_1RA---_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4845_07 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RG0RF_1RA---_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4845_08 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RG1RF_0LD---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4845_09 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RG1RF_0LG---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4845_10 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_1LB0RF_1RA0RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4845_11 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_1LB0RF_1RA1RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4845_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RD1LE_0RF0LB_1RA0RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4845_13 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RD1LE_0RF0LB_1RA1RG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001101 d1=000101 d1a=- *)
Lemma sbc7_4845_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RB0LD_1LB0LG_0RF1LA_0RD---_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1LB0RD_1RB0RG_0LF1RA_0LD---_0RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1;0;1] [0;0;0;1;0;1] [1;1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.
