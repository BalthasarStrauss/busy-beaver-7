(* SBC7_4645.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4645) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4645_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_0LE0LF_0RA1RC_1RA1LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4645_01 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_0LE0LF_1RA1RC_0RD1LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4645_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_0LE0LF_1RA1RC_1RA1LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4645_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_0LE0LF_1RA1RC_1RA1LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_4645_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_0LE0LF_1RF1RC_1RA1LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_4645_05 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_0LE0LF_1RF1RC_1RA1LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4645_06 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_1LE0LF_0RD0LF_1RA1LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4645_07 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_1LE0LF_0RE0LF_1RA1LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4645_08 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_1LE1RE_0LF0LF_1RA1LD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4645_09 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE0LF_1RA0LF_0RD1LC_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4645_10 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE0LF_1RA0LF_0RD1LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4645_11 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE0LF_1RA0LF_1RA1LC_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4645_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE0LF_1RA0LF_1RA1LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4645_13 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE0LF_1RA0LF_1RA1LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_4645_14 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE0LF_1RF0LF_1RA1LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;0;0] 15000%N. Qed.
