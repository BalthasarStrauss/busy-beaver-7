(* SBC7_7337.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7337) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7337_00 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_0RG0LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7337_01 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_0RG0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7337_02 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_0RG0LA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7337_03 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RG0LA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7337_04 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RG0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7337_05 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RG0LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7337_06 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RG0LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_7337_07 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RE_---1RA_0RF1LF_0LA0RG_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7337_08 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RG_1RF0RE_0RC1RD_0RG0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7337_09 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD---_1LB1RF_0LA1LB_0RG0LA_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7337_10 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD---_1LB1RF_0LA1LB_0RG0LE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7337_11 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD---_1LB1RF_0LA1LB_0RG0RC_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7337_12 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD---_1LB1RF_0LA1LB_0RG0RC_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7337_13 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD---_1LB1RF_0LA1LF_0RG0LE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7337_14 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD---_1LB1RF_0LA1RE_0RG0LA_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
