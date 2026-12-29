(* SBC7_4483.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4483) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4483_00 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RD1RC_1LE---_---1LF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1LD1LC_1RE---_---1RF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4483_01 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0LB---_1RF1LE_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4483_02 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0LB0RF_1RF1LE_0RD1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4483_03 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0LB0RF_1RF1LE_0RG1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4483_04 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0LB0RF_1RF1LE_1LC1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4483_05 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0LB0RF_1RF1LE_1LF1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4483_06 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0LB0RF_1RF1LE_1RD1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4483_07 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0LB0RF_1RF1LE_1RG1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4483_08 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RF0LD_0RE0RB_0LB---_0LD0RA_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4483_09 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RG0LD_1RE1LF_1RF---_1RA0RF_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4483_10 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RD0RC_1LE1RF_0LB---_0RD0RE_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LD0LC_1RE1LF_0RB---_0LD0LE_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4483_11 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RD0RD_0LB1RE_0RF0LA_1LG0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LD0LD_0RB1LE_0LF0RA_1RG0LC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4483_12 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RE0LD_0RC0RD_1LF1RC_0LB---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LE0RD_0LC0LD_1RF1LC_0RB---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4483_13 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RE0RD_0LB0RC_1LF1RC_0LB---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LE0LD_0RB0LC_1RF1LC_0RB---_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4483_14 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RE0RD_0LB0RC_1LF1RC_0LB---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LE0LD_0RB0LC_1RF1LC_0RB---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
