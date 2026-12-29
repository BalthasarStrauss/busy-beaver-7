(* SBC7_1388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1388_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LF_0RD1RB_0RG---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1388_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LF_0RF0RG_0LA0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1388_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LF_1RB0RD_---1RG_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1388_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LF_1RB0RD_0RG1RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1388_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LF_1RB1RD_---1RG_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1388_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LF_1RB1RD_0RG1RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1388_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LG_0RF---_1LE1RA_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1388_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LG_0RF---_1LE1RA_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1388_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LG_0RF---_1LG1RA_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1388_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LG_0RF---_1RA0LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1388_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LG_0RF---_1RA1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1388_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LG_0RF---_1RA1RA_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1388_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LG_0RF---_1RA1RA_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1388_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LG_0RF---_1RA1RG_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1388_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0LG_0RF1RB_1RC0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
