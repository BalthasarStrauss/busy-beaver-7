(* SBC7_9297.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9297) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9297_00 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA1LC_1LF---_1RF0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA1RC_1RF---_1LF0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9297_01 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA1RF_0LF---_1LC0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA1LF_0RF---_1RC0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9297_02 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_1LA1RC_1LF1LB_0LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_1RA1LC_1RF1RB_0RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9297_03 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1LA_0LA0RE_0LF1RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1RA_0RA0LE_0RF1LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9297_04 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1LA_0LA0RG_0LF0LB_0RC0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1RA_0RA0LG_0RF0RB_0LC0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9297_05 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1LA_0LA0RG_0LF0RC_0RC0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1RA_0RA0LG_0RF0LC_0LC0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9297_06 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1LA_0LA0RG_0LF0RG_0RC0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1RA_0RA0LG_0RF0LG_0LC0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9297_07 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1LA_0LA0RG_0LF1RB_0RC0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1RA_0RA0LG_0RF1LB_0LC0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9297_08 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1LD_0RD0RE_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1RD_0LD0LE_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9297_09 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RA_0LA0RF_0LA1RD_0LD0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9297_10 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RA_0LA0RF_0LA1RD_0LE0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9297_11 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RA_0LA0RF_0RB1RD_0LD0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9297_12 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RA_0LA0RF_0RB1RD_0LG0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9297_13 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RA_0RA0RF_0LA1RD_0LE0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9297_14 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RA_0RD0RE_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LA_0LD0LE_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
