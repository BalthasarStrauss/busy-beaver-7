(* SBC7_5393.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5393) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_00 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RD_0LB1RG_0LE---_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5393_01 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RF_0LB---_1RA0LG_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_02 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_03 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_04 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_05 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_06 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_07 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_08 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_09 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_10 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_11 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_12 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_13 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5393_14 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LF_1LE1RG_0LB---_0LB---_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
