(* SBC7_3515.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3515) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3515_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RD_1LA0RC_1LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LD_1RA0LC_1RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3515_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RE_1LA0LF_1LD0RA_0LA0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LE_1RA0RF_1RD0LA_0RA0LF_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3515_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RE_1LA0LF_1LD0RA_0LA1RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LE_1RA0RF_1RD0LA_0RA1LB_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0LA_0RF0LE_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_04 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0LA_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_05 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0LB_0RF0LE_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_06 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0LB_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3515_07 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0LC_0RF0LE_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0LC_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0LE_0RF0LE_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_10 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0LF_0RF0LE_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0RA_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0RC_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0RD_0RF0LE_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3515_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0RD_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
