(* SBC7_4922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4922_00 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1LE0LD_1RA0LF_0LD1RC_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4922_01 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1RA0LC_0RF---_0LB1LG_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4922_02 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1RA1LE_0LC0LF_0RE1LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4922_03 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1RA1LE_0LC0LF_1LD0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4922_04 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1RA1LE_0LC0LF_1LD1RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4922_05 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1RB1LE_0LB0LF_0LC---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4922_06 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1RB1LE_1LE0LF_0LC---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=111001 d1a=- *)
Lemma sbc7_4922_07 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RF_---1LE_1RA0LF_0LB0LC_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4922_08 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RF_1LE0LD_1RA1LF_0LD0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4922_09 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RF_1RA1LE_0LC0LF_0RE0LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4922_10 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RF_1RA1LE_0LC0LF_0RE0LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4922_11 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RF_1RA1LE_0LC0LF_0RE1LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4922_12 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1LF_1RA0LE_1LC1RE_0RD0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4922_13 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RA_0RA0LE_1LF1RC_1LB0LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4922_14 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RA_0RA0LE_1LF1RC_1LB1LD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.
