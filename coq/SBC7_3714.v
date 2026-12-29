(* SBC7_3714.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3714) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3714_00 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1RE1RG_1LB1RF_0RA---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3714_01 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1RE1RG_1LB1RF_0RA---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3714_02 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1RE1RG_1LB1RF_0RA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3714_03 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LC0RD_1RE0RD_1LB1RF_0RA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3714_04 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD---_1RE0RD_1LF1RG_1RD1LA_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3714_05 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD---_1RF1LA_1LD1RG_1RE0RF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3714_06 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_0RF0LE_1LB0RE_---1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3714_07 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_0RF0LE_1LB0RE_---1RG_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3714_08 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_0RF0LE_1LB1LD_---1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3714_09 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_0RF0RA_1LB1LD_---1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3714_10 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_0RF0RA_1LB1RG_---1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3714_11 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_0RF0RB_1LB1LD_---1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3714_12 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_0RF1RB_1LB1LD_---1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3714_13 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_0RG0LE_1LB1RF_0RA0RC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3714_14 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_1RE0RD_1LB1RF_0RA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
