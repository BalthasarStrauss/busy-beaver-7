(* SBC7_4877.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4877) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4877_00 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RG_---1LE_1RA1LF_1LB0LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4877_01 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1LA_0LB0LE_1RB0LC_0LG0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1RA_0RB0RE_1LB0RC_0RG0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4877_02 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RE_1LB1LC_0LF0LA_0LG0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1LE_1RB1RC_0RF0RA_0RG0LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4877_03 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RG_1LE0LD_1LA0LC_0RA0LF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4877_04 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RG_1LE0LD_1LA1RB_0RA0LF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4877_05 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RG_1LE0LD_1LA1RF_0RA0LF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4877_06 : ~halts (TM_from_str "1RB0RA_1RC0LG_0RD0RD_1RE---_1RF0LF_1LG0RC_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4877_07 : ~halts (TM_from_str "1RB0RA_1RC0LG_0RD1LF_1LE1RE_1RC0LA_---0LB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RG_0LD1RF_1RE1LE_1LC0RA_---0RB_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4877_08 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD0RF_---0LE_1LB1LE_1RC1LB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD0LF_---0RE_1RB1RE_1LC1RB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4877_09 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD0RF_---0LE_1LB1LE_1RC1LF_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD0LF_---0RE_1RB1RE_1LC1RF_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4877_10 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4877_11 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4877_12 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4877_13 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4877_14 : ~halts (TM_from_str "1RB0RA_1RC0RA_0RD1RC_1LE---_1LF0LG_1LG1LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_0LD1LC_1RE---_1RF0RG_1RG1RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
