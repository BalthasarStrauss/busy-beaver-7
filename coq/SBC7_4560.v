(* SBC7_4560.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4560) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=00 d1=10 d1a=11 *)
Lemma sbc7_4560_00 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RE_1LB0LA_0RF0RC_1RA---_1RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=010110 d1a=01011 *)
Lemma sbc7_4560_01 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RF_---0LE_0LC1LA_1RB1RA_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LF_---0RE_0RC1RA_1LB1LA_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=010110 d1a=01011 *)
Lemma sbc7_4560_02 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RF_---0LE_0LC1LA_1RB1RA_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LF_---0RE_0RC1RA_1LB1LA_1LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_4560_03 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RF_---0LE_0LC1LG_1RB1RA_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LF_---0RE_0RC1RG_1LB1LA_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_4560_04 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RF_---0LE_0LC1LG_1RB1RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LF_---0RE_0RC1RG_1LB1LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_4560_05 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RG_0LA0LE_0RF0LF_0LB---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LG_0RA0RE_0LF0RF_0RB---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_4560_06 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LD0RA_1RF0LE_1LF0LB_0LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_1RD0LA_1LF0RE_1RF0RB_0RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4560_07 : ~halts (TM_from_str "1RB0LG_1RC1LE_0LD0LA_0RE1RD_1LF0RF_0LB1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_0RD0RA_0LE1LD_1RF0LF_0RB1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4560_08 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD---_1LE1RF_0LB0RF_1RA0LD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4560_09 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD---_1LE1RF_0LB1RF_1RA0LB_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4560_10 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD---_1LE1RG_0LB0RF_0RC0LD_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4560_11 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD---_1LE1RG_0LB1RF_0RC0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4560_12 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD---_1RE1RF_0LB0RF_1RA0LD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4560_13 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD---_1RE1RF_0LB1RF_1RA0LB_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4560_14 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD---_1RE1RG_0LB1RF_0RC0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
