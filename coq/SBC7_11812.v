(* SBC7_11812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11812_00 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB0RG_1RF0LC_0RA0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11812_01 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB0RG_1RF0LC_0RA1LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11812_02 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LF_1LB0RG_0RD0LC_1RD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11812_03 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RA_1LB0RG_0RD0LF_1RD0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11812_04 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RA_1LB0RG_0RD1LF_0LE1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_11812_05 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RC_0LA0RB_1LF0RE_0LG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_11812_06 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RC_0LA0RB_1LF0RF_1LG0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_11812_07 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RC_0LA0RB_1LF1RF_1LG0LB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_11812_08 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RC_0LA0RB_1LF1RG_---0LB_1LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11812_09 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RC_0LA0RF_1LB0LE_1RG---_1RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11812_10 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RF_1LB---_1RG0LC_1LA0RG_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11812_11 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RG_0LE1RB_1RF1LD_0RA1LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_11812_12 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RG_1LE---_1LF0RB_1LB0LF_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RE_1LD0LG_1RE---_1RF0LB_1RB0RF_1LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11812_13 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD1LB_1LB---_1RF0LC_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11812_14 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD1LB_1LB---_1RF0LC_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
