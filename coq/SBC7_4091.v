(* SBC7_4091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4091_00 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RE0LD_1LA---_1LD1RF_0LC0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LE0RD_1RA---_1RD1LF_0RC0LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4091_01 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RE0LD_1LA---_1LD1RF_0LC0RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LE0RD_1RA---_1RD1LF_0RC0LG_1LB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4091_02 : ~halts (TM_from_str "1RB0LF_1LC1LE_1LD0LC_0LE0LG_1RA1RF_1RB0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1RD0RC_0RE0RG_1LA1LF_1LB0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4091_03 : ~halts (TM_from_str "1RB0LF_1LC1LE_1LG0LD_1RA1LG_---1RA_0LD0RD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1RG0RD_1LA1RG_---1LA_0RD0LD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4091_04 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RB0LD_1RA1LG_---1RA_0LD0RD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LB0RD_1LA1RG_---1LA_0RD0LD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_4091_05 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RD0LB_---0RA_0LE1RF_0RC0RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_4091_06 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RD0LB_---0RA_0LE1RF_0RC0RG_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_4091_07 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RD0LB_---0RA_0LE1RF_0RC0RG_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_4091_08 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RD0LB_0LC0RA_1LE1RF_---0RG_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4091_09 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RE0LD_1RA1LG_---1RA_0LD0RD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LE0RD_1LA1RG_---1LA_0RD0LD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1001 d1a=1 *)
Lemma sbc7_4091_10 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RE0RD_---0RE_1RF0LB_1LB1RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LE0LD_---0LE_1LF0RB_1RB1LG_0LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4091_11 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RF0LD_1RA1LG_---1RA_0LD0RD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LF0RD_1LA1RG_---1LA_0RD0LD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4091_12 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LD0RD_1RA0LE_0RB0LA_---0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4091_13 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LD0RD_1RA0LE_0RB0LE_---0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4091_14 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LD0RD_1RA0LE_0RB1RC_---0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
