(* SBC7_7952.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7952) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7952_00 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA1RB_0RF1RG_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7952_01 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA1RB_1RF---_1RA0LG_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7952_02 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA1RB_1RF0RG_1RA0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7952_03 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA1RE_0RF0RG_0LA0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7952_04 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA1RE_0RF1RG_0LA0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7952_05 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA1RG_0RF---_1RA0RB_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7952_06 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA1RG_0RF0RD_0LA0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7952_07 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LE1RB_0RG1RF_0LA---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7952_08 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0RE0LG_0RG1LF_0LA---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7952_09 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RF_0LE0LG_1RB1LD_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7952_10 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RF_0RE0LG_0LA1LE_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7952_11 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD---_0LE0LB_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_7952_12 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD0RE_0LA0LG_1RF---_1RA0RB_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_7952_13 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD0RE_0LA0LG_1RF---_1RA0RB_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_7952_14 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD0RE_0LA0LG_1RF---_1RA0RB_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
