(* SBC7_6854.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6854) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6854_00 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD---_1LA1RE_1LA1LF_1RD0LG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6854_01 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD---_1RF0LE_0LF1LE_1RD1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6854_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_0RC0LB_1LB1RF_0RD---_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6854_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_0RC0LB_1LB1RF_1LE0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6854_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD0LE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6854_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0RD0LF_1RG0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0LD0RF_1LG0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_6854_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LG1LE_---0LF_1LG1LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RG1RE_---0RF_1RG1RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6854_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RE_1LB0LD_1LD1RF_0LA0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LE_1RB0RD_1RD1LF_0RA0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6854_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RE_1LB0RB_0RC1RF_1RA1RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6854_09 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RE_1LB1LB_0RC1RF_1RA1RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6854_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RE_1RF0LE_---1LC_1RG1LF_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6854_11 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_---0LE_1LB1RC_1RA0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6854_12 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_---0LE_1LB1RC_1RA1RE_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6854_13 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_---0LE_1LB1RE_1RA0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6854_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_---0LE_1LB1RE_1RA1RE_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
