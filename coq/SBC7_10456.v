(* SBC7_10456.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10456) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10456_00 : ~halts (TM_from_str "1RB1RA_0LC0LG_0RF1RD_1RE---_1LF0RC_0LA0LG_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_10456_01 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RF0LD_1LE0RC_1LC1LB_0LG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0RG_1LF0RD_1RE0LC_1RC1RB_0RG0LA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_10456_02 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RF0LD_1LE0RC_1LC1LB_1LC0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0RG_1LF0RD_1RE0LC_1RC1RB_1RC0LA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_10456_03 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RF0LD_1LE0RC_1LC1LB_1LC0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0RG_1LF0RD_1RE0LC_1RC1RB_1RC0LA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_10456_04 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RF0LD_1LE0RC_1LC1LB_1LC0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0RG_1LF0RD_1RE0LC_1RC1RB_1RC0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10456_05 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RD0LD_0RE0LE_1LB1RF_0RG---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10456_06 : ~halts (TM_from_str "1RB1RA_0LC0RC_0RG0RD_1LE0LD_1LF1RE_1RG0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_10456_07 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RF0LD_1LE1LG_0LC1LB_0RA---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LC_1LF0RD_1RE1RG_0RC1RB_0LA---_0LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_10456_08 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RF0LD_1LE1LG_0RE1LB_0RA---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LC_1LF0RD_1RE1RG_0LE1RB_0LA---_0LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10456_09 : ~halts (TM_from_str "1RB1RA_0LC0RD_0RE0LD_1RA1RE_1RF---_1LG0LB_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10456_10 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10456_11 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10456_12 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10456_13 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10456_14 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB1LA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
