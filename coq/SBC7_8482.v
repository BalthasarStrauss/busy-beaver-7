(* SBC7_8482.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8482) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8482_00 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1LD_0RA1LF_1LB0RB_0RE0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1RD_0LA1RF_1RB0LB_0LE0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8482_01 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1RD_0LA---_0LF0LF_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1LD_0RA---_0RF0RF_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8482_02 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1RD_0LA---_0LF0RA_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1LD_0RA---_0RF0LA_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8482_03 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1RD_0LA---_0LF0RC_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1LD_0RA---_0RF0LC_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8482_04 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1RD_0LA---_0LF1LB_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1LD_0RA---_0RF1RB_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8482_05 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1RD_0LA---_1LB0RB_0RE0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1LD_0RA---_1RB0LB_0LE0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8482_06 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1RD_0LA0LG_1LB0RB_0RE1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1LD_0RA0RG_1RB0LB_0LE1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8482_07 : ~halts (TM_from_str "1RB1LE_0LC1RG_0LA1RD_0RE---_1LF0RC_0LA1LG_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LG_0RA1LD_0LE---_1RF0LC_0RA1RG_0LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_8482_08 : ~halts (TM_from_str "1RB1LE_0LC1RG_0LF1RD_1LC0RE_1LC0RA_1RA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8482_09 : ~halts (TM_from_str "1RB1LE_0LC1RG_0RA1LD_0LE0RB_1LF---_0LC1RG_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8482_10 : ~halts (TM_from_str "1RB1LE_0LC1RG_0RA1LD_0LE0RF_1LF---_0LC1RG_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8482_11 : ~halts (TM_from_str "1RB1LE_0LC1RG_0RA1LD_0RA0RB_0LF---_1LB---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8482_12 : ~halts (TM_from_str "1RB1LE_0LC1RG_0RA1LD_0RA0RB_0LF---_1LB0RF_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8482_13 : ~halts (TM_from_str "1RB1LE_0LC1RG_0RA1LD_0RA0RB_0LF0RB_1LB---_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8482_14 : ~halts (TM_from_str "1RB1LE_0LC1RG_0RA1LD_0RA0RB_1RA0LF_1LB---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
