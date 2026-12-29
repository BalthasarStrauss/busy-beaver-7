(* SBC7_5853.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5853) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_5853_00 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_0RC0RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_5853_01 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_0RC1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_5853_02 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_0RC1RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=101 *)
Lemma sbc7_5853_03 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_0RG0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5853_04 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_1LE0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5853_05 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_1LE0RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_5853_06 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_1LE1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_5853_07 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_1LE1RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_5853_08 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0RA_1RA0LC_0RG0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_5853_09 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0RA_1RA0LC_0RG0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_5853_10 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0RA_1RA0LC_0RG0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_5853_11 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0RA_1RA0LC_0RG1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_5853_12 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0RA_1RA0LC_0RG1RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_5853_13 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0RA_1RA0LC_0RG1RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5853_14 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE1LF_1RA1RD_1RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.
