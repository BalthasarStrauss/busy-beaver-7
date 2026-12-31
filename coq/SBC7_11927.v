(* SBC7_11927.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11927) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_00 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0LF_1LB---_0RG0RE_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_01 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0LF_1LB---_0RG0RE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_02 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0LF_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_03 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0LF_1LB---_0RG0RE_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11927_04 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RA_0LF0RG_1RD0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_11927_05 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RA_0LF0RG_1RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_11927_06 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RA_0LF1LB_1RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11927_07 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RA_0LF1RE_1RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_08 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RA_1LB---_0RG0RE_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_09 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RA_1LB---_0RG0RE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_10 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RA_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_11 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RA_1LB---_0RG0RE_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_12 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RA_1LB0RE_0RD1LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_13 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RA_1LB1RG_0RD1LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11927_14 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LF1LD_0LE0RB_1LB---_0RG0RE_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
