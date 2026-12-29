(* SBC7_7797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7797_00 : ~halts (TM_from_str "1RB1LC_1LC0RG_1LD0RA_0RE---_1RC0LF_1LE1RD_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_7797_01 : ~halts (TM_from_str "1RB1LC_1LC0RG_1LE0LD_1LE---_1RF0LB_1LA0RB_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1RE0RD_1RE---_1LF0RB_1RA0LB_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7797_02 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RA0LD_1RE0LA_0RF0LB_1RC1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7797_03 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RA0LD_1RE0LA_0RF1LB_1RC1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7797_04 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RB0LD_1LE---_0LF0LF_0LB0RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1LB0RD_1RE---_0RF0RF_0RB0LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7797_05 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RB0LD_1LE---_0LF0LF_0LB0RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1LB0RD_1RE---_0RF0RF_0RB0LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7797_06 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RB0LD_1LE---_0LF0LF_0LB1RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1LB0RD_1RE---_0RF0RF_0RB1LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7797_07 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RB0LD_1LE---_0LF0LF_0LB1RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1LB0RD_1RE---_0RF0RF_0RB1LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7797_08 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RB0LD_1LE---_1RE0LF_0LB1RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1LB0RD_1RE---_1LE0RF_0RB1LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7797_09 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RB1LD_1LE---_1LF0RF_0LG0LD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1LB1RD_1RE---_1RF0LF_0RG0RD_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_7797_10 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RB1LD_1LE0LD_1LF0RD_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1LB1RD_1RE0RD_1RF0LD_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_7797_11 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RB1LD_1LE0LD_1LF0RD_1LB0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1LB1RD_1RE0RD_1RF0LD_1RB0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7797_12 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RD0LD_0LE0RF_0RC0LB_0RA---_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7797_13 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RD0LD_0LE0RF_1LC0LB_0RA---_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7797_14 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RD0LD_0LE0RF_1LC0LE_0RA---_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.
