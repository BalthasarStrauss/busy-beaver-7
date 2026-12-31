(* SBC7_11532.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11532) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11532_00 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RD1LC_1RA0LE_0RD0RF_1LB0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11532_01 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RD1LC_1RA0LE_0RD0RF_1LB0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11532_02 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RD1RC_1LE0RA_1RD0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11532_03 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RD1RC_1LE0RA_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11532_04 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RD1RC_1LE1LD_1RF0LD_---0RA_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11532_05 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RE1LD_1LB1LC_0RD1LF_0LB0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LE1RD_1RB1RC_0LD1RF_0RB0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11532_06 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RE1LD_1LB1RE_0RD1LF_0LB0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LE1RD_1RB1LE_0LD1RF_0RB0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11532_07 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF0LD_0RE1RB_1LB1RC_0RE0LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11532_08 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_0RD0LE_1LC---_1LB0RA_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11532_09 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_0RD0LE_1LC---_1LE0RA_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11532_10 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_1LE1LB_0LC0LB_0RA---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LF1RD_1RE1RB_0RC0RB_0LA---_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11532_11 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_1LE1LB_0RD0LB_0RA---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LF1RD_1RE1RB_0LD0RB_0LA---_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11532_12 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_1LE1LF_0LC0LB_0RA---_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LF1RD_1RE1RF_0RC0RB_0LA---_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11532_13 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_1LE1RE_0LC0LB_0RA---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LF1RD_1RE1LE_0RC0RB_0LA---_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11532_14 : ~halts (TM_from_str "1RB1RE_0LC1LA_0LD1RD_0LE0LC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
