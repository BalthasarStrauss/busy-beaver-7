(* SBC7_2624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_00 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1LD_1RF1RF_1RD0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_01 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1RD_1RF0LB_1RB0RG_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_02 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1RD_1RF0LB_1RB0RG_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_03 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1RD_1RF0LB_1RB0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_04 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1RD_1RF0LB_1RB0RG_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_05 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1RD_1RF0LD_1RB0RG_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_06 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1RD_1RF0LD_1RB0RG_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_07 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1RD_1RF0LD_1RB0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_08 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1RD_1RF0LD_1RB0RG_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2624_09 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD0RF_1LE---_0LA1LB_1RG0RB_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_10 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD1LD_1LA0LB_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_11 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD1LD_1LA0LB_1RF1RA_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_12 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD1LD_1LA0LD_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_13 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD1LD_1LA0LD_1RF0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2624_14 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD1LD_1LA0LD_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
