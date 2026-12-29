(* SBC7_4523.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4523) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_4523_00 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD---_1LE1RA_1RD0LF_1LD0LE_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RD_1LD---_1RE1LA_1LD0RF_1RD0RE_0LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_4523_01 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD---_1LE1RA_1RD0LF_1LD0LE_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RD_1LD---_1RE1LA_1LD0RF_1RD0RE_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_4523_02 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD0RG_1LE0RB_0LF0LB_1LG---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4523_03 : ~halts (TM_from_str "1RB0LG_1RC0LE_0LD0RA_1RE0LD_1LB1RF_0RG---_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4523_04 : ~halts (TM_from_str "1RB0LG_1RC0LE_0LD0RC_0RF1RE_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4523_05 : ~halts (TM_from_str "1RB0LG_1RC0LE_0LD0RF_1LB0RE_0RC0LC_1RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4523_06 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD0RD_1RC0RE_0LA1LF_0LG---_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RE_1RD0LD_1LC0LE_0RA1RF_0RG---_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4523_07 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD0RF_0RF0LB_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4523_08 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD0RF_0RF0LE_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_4523_09 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD1RA_1RC0RB_1LF1LG_1LC1LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RE_1RD1LA_1LC0LB_1RF1RG_1RC1RE_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4523_10 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4523_11 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA---_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4523_12 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4523_13 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA---_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4523_14 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1LF_1LB0RC_1LA1LC_0RE---_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD1RF_1RB0LC_1RA1RC_0LE---_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
