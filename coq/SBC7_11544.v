(* SBC7_11544.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11544) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11544_00 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RE1LD_1LB0RA_0RA1RB_0LC0LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LE1RD_1RB0LA_0LA1LB_0RC0RG_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11544_01 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RE1LD_1LB0RA_0RA1RF_0LC1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LE1RD_1RB0LA_0LA1LF_0RC1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11544_02 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RE1LD_1LB0RB_0RD0LG_0RA---_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LE1RD_1RB0LB_0LD0RG_0LA---_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_11544_03 : ~halts (TM_from_str "1RB1RE_0LC1LG_---0RD_0LE0RG_1LF1LC_1LG0LA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_---0LD_0RE0LG_1RF1RC_1RG0RA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11544_04 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LF0LD_0RE---_1LC0RA_1LG1LB_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1RF0RD_0LE---_1RC0LA_1RG1RB_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11544_05 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LF0LD_0RE---_1LC0RA_1LG1LB_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1RF0RD_0LE---_1RC0LA_1RG1RB_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11544_06 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA---_0RF0LB_1RC0RD_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11544_07 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA---_0RF0LC_0LC0RD_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11544_08 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA---_0RF0LG_0LC0RD_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11544_09 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA---_0RF0LG_0LC0RD_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11544_10 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA---_0RF0LG_1RC0RD_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11544_11 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA---_0RF0LG_1RC0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11544_12 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LB_0RF0LD_1RC0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11544_13 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LB_0RF0LD_1RC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11544_14 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LD_0RF0LD_1RC0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
