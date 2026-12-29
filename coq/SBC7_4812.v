(* SBC7_4812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4812_00 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RB0LD_1LE1LF_1LC0LG_0RA1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LB0RD_1RE1RF_1RC0RG_0LA1LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4812_01 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RB0LD_1LE1LG_1LC0LF_0LC1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LB0RD_1RE1RG_1RC0RF_0RC1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4812_02 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RB0LD_1LE1LG_1LC0LF_0LC1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LB0RD_1RE1RG_1RC0RF_0RC1LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4812_03 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RB0LD_1LE1LG_1LC0LF_0LC1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LB0RD_1RE1RG_1RC0RF_0RC1LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4812_04 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RB0LD_1LE1RF_1LC0LG_0LA1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LB0RD_1RE1LF_1RC0RG_0RA1LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4812_05 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LB_---0RE_1RA1RF_0RG0RD_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4812_06 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LB_0LA0RE_1RA0LD_1LG0RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4812_07 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LB_0LA0RE_1RA0LD_1LG0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4812_08 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LB_0LG0RE_1RA0LD_0RE0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4812_09 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LB_0LG0RE_1RA0LD_1LG0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4812_10 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LB_0RC0RE_1RA0RG_0LC0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4812_11 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LB_0RC0RE_1RA1RG_0LC0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4812_12 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LB_0RG0RE_1RA1LF_0LC0RD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4812_13 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LB_1LG0RE_1RA0LD_0RE0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4812_14 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RD0LD_1LE0RA_1LC0LG_---1RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LD0RD_1RE0LA_1RC0RG_---1LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
