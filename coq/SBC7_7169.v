(* SBC7_7169.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7169) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_1LF0LA_0RF0RG_0RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_1RC0LA_0RF0RG_0RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_1RC0LA_0RF0RG_1RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_1RD0LA_0RF0RG_0RB1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_1RF0LA_0RC0RG_1LD---_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7169_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_0RD0RC_0RE0LG_1RF1RA_0LA---_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7169_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_0RD0RG_0RE0LF_1LA1RA_0LB0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_0RC0LA_0RG0RF_---0RG_1RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_0RC0LA_0RG0RF_---0RG_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_0RG0LA_0RC0RF_1RD0RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_0RG0LA_0RC0RF_1RD0RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_1RG0LA_0RC0RF_1RD0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_1RG0LA_0RC0RF_1RD0RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_1RG0LA_0RC0RF_1RD0RC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7169_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_1RG0LA_0RC0RF_1RD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
