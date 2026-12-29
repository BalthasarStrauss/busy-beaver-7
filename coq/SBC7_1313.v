(* SBC7_1313.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1313) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1313_00 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RG_1RF0RD_0RC0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1313_01 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RG_1RF0RD_0RC1LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1313_02 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RG_1RF0RD_0RC1LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1313_03 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1LA_0RD1RF_0RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1313_04 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1LA_0RD1RF_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1313_05 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1LF_0RD0LB_0RG---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1313_06 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1LF_0RD1RB_0RG---_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1313_07 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1LF_0RD1RB_0RG---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1313_08 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1LF_0RD1RD_0RG---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1313_09 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1LF_0RD1RF_0RG---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1313_10 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1RA_0LD1RF_0RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1313_11 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1RA_0RD0LC_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1313_12 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1RA_0RD0LD_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1313_13 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1RA_0RD0RD_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1313_14 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1RA_0RD1RB_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
