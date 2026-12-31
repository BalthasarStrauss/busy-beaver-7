(* SBC7_14711.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14711) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_00 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0LF_1LE1RG_0LB0LC_0LE0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_01 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0LF_1LE1RG_0LB0LC_1LD---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_02 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0LF_1LE1RG_0LB1RC_1LE0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_03 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0RE_1RE1LB_1LF1RG_1LD0LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_04 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD1LE_1LE1RB_0LB0RA_0LG---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_05 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD1LE_1LE1RB_0LB0RA_0LG---_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14711_06 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD1LF_1LE1RB_0LB---_0LG0RA_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_07 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD1LG_1LE1RB_0LB0LC_0LE---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14711_08 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0LA_0RB0LE_0LG0LC_0RG---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_09 : ~halts (TM_from_str "1RB0RC_1RC1RF_1RD1LE_1LA0LE_0LB0RA_0LG---_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_10 : ~halts (TM_from_str "1RB0RC_1RC1RF_1RD1LE_1LA0LE_0LB0RA_0LG---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_11 : ~halts (TM_from_str "1RB0RC_1RC1RF_1RD1LE_1LA0LE_0LB0RA_0LG---_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14711_12 : ~halts (TM_from_str "1RB0RC_1RC1RF_1RD1LG_0LE0LG_0LB0RF_1LE0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14711_13 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LC1LD_1LA0LE_0LF---_0RF1LD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14711_14 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LC1LD_1LA0LE_1LF---_1RA0RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
