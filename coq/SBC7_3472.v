(* SBC7_3472.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3472) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3472_00 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_1RE0LA_1RF0LE_1LD0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3472_01 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_1RE0LA_1RF1LD_1LD---_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3472_02 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_1RE0LA_1RF1LD_1LD0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3472_03 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RC_0LA1LB_1LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD1LC_0RA1RB_1RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3472_04 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RC_0LA1LB_1LF0RA_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD1LC_0RA1RB_1RF0LA_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3472_05 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RD_1LD0RA_1LF---_1LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD1LD_1RD0LA_1RF---_1RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3472_06 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0RE0LA_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3472_07 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0RE0LB_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3472_08 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0RE0LE_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3472_09 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0RE0RC_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3472_10 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0RE0RD_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3472_11 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0RE0RF_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3472_12 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0RE0RG_0RF0LE_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3472_13 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0RE0RG_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3472_14 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0RE1LA_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
