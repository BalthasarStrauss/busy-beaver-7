(* SBC7_11472.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11472) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11472_00 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA---_0RG0RE_0LF1RD_0LB1LF_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11472_01 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA---_1LB0RE_1RF0RG_0LB0LF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11472_02 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA---_1RE0RE_0LF1RG_0LB1RG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11472_03 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA---_1RG0RE_0LF1RG_0LB0RD_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11472_04 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LD---_0RF1RE_0RA0LB_0LG0RE_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11472_05 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LD---_0RF1RE_0RA0LB_0LG0RE_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11472_06 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LD0RA_1RC0LE_1LD0LC_0RC1RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11472_07 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LD0RA_1RC0LE_1LD0LE_0RC1RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_11472_08 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LD0RF_---0LE_1RE1RA_1RC0LG_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RF_1RD0LF_---0RE_1LE1LA_1LC0RG_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [1;1;1;1;1;1] [1] [1;0;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_11472_09 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RC_1LE0RB_---0LB_0RF0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=0111 *)
Lemma sbc7_11472_10 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RD_1LE0RB_0RA0LB_0RF0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=0111 *)
Lemma sbc7_11472_11 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RG_1LE0RB_0LA0LB_0RF0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11472_12 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD1LC_1LE1RG_1RA0LB_---0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11472_13 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA---_0RE0LF_1LF0RF_0LB0RF_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA---_0LE0RF_1RF0LF_0RB0LF_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11472_14 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA---_0RE0LF_1LF0RF_0LB1RC_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA---_0LE0RF_1RF0LF_0RB1LC_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
