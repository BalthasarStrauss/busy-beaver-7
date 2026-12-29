(* SBC7_6544.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6544) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_00 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RF0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_01 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RF0RF_0RA0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_02 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RF0RF_0RA0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_03 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RF0RF_0RA0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6544_04 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RF1RF_0RA0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6544_05 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RF1RF_0RA0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6544_06 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RF1RF_0RA0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_07 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RG0RF_0LE---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_08 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RG0RF_0LE---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_09 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RG0RF_0RA---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_10 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RG1RF_0LA---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_11 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RG1RF_0LA---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_12 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RG1RF_0LD---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6544_13 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RG1RF_0LG---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6544_14 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE0LB_0RG1RF_0RA---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
