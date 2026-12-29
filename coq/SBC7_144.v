(* SBC7_144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_144_00 : ~halts (TM_from_str "1RB0LB_0RC0LB_0LD1LD_0RE---_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_144_01 : ~halts (TM_from_str "1RB0LB_0RC0LB_0LD1RG_0RE---_1LF1LB_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_144_02 : ~halts (TM_from_str "1RB0LB_0RC0LB_0LD1RG_0RE1RD_1LF---_0LA0RB_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_144_03 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1LE_0LA0RB_0RE1RF_0RD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_144_04 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1LE_0LA0RB_0RF---_0LD1RG_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_144_05 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1LE_0LA0RE_0RF---_0LD1RG_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_144_06 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1LE_0LA0RE_0RF---_1LB1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_144_07 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1LE_0LA0RE_0RF---_1RG1RG_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_144_08 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0LF1RD_0RG1RF_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_144_09 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF0RD_0LA1RG_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_144_10 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF0RD_0LG1RF_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_144_11 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF0RD_1RG0RB_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_144_12 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF0RD_1RG0RB_1LG1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_144_13 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF1LG_0LA0RB_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_144_14 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0LG_0RF1RD_1LG0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
