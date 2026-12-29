(* SBC7_3668.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3668) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3668_00 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LE_0LA1LE_0LF0RG_1LA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RE_0RA1RE_0RF0LG_1RA1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3668_01 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LE_0LA1LE_0LF0RG_1LC1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RE_0RA1RE_0RF0LG_1RC1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3668_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LE_0RA1LE_0LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RE_0LA1RE_0RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3668_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LE_0RA1LE_0LF0RA_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RE_0LA1RE_0RF0LA_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3668_04 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LE_0RC1LE_0LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RE_0LC1RE_0RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3668_05 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LE_0RC1LE_0LF0RA_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RE_0LC1RE_0RF0LA_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3668_06 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LG_0LA1LE_0LF0RA_1LC1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RG_0RA1RE_0RF0LA_1RC1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3668_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LG_0LA1LE_0LF0RC_1LA1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RG_0RA1RE_0RF0LC_1RA1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3668_08 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LG_0LA1LE_0LF0RC_1LC1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RG_0RA1RE_0RF0LC_1RC1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3668_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LG_0LA1LE_0LF1RC_1LC1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RG_0RA1RE_0RF1LC_1RC1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_3668_10 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RA_0LC1LE_0LD0LF_0RF0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0LA_0RC1RE_0RD0RF_0LF0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_3668_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RA_0LC1LE_0LD1LF_0RG---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0LA_0RC1RE_0RD1RF_0LG---_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_3668_12 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RA_0LC1LE_0LD1LF_0RG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0LA_0RC1RE_0RD1RF_0LG---_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3668_13 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RA_0RC1LE_1RF---_1RD1LG_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3668_14 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB1LG_0LA1LE_0LF0RA_1LC1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB1RG_0RA1RE_0RF0LA_1RC1RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
