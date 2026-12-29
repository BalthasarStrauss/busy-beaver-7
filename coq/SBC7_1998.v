(* SBC7_1998.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1998) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1998_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_0RE---_1RF0LG_1RA0RF_0LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1998_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_0RE---_1RF0LG_1RA0RF_0LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1998_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_0RE---_1RF1LG_1RA0RF_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1998_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_0RE---_1RF1LG_1RA0RF_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1998_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_0RE---_1RF1LG_1RA0RF_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1998_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_0RE---_1RF1LG_1RA0RF_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1998_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_0RE---_1RF1LG_1RA0RF_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_1998_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_0RE---_1RF1LG_1RA0RF_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1998_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LF_1RE---_1RB0RD_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RF_1LE---_1LB0LD_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1998_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LF_1RE---_1RB0RD_1LC0LG_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RF_1LE---_1LB0LD_1RC0RG_0RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1998_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LF_1RE0LC_1RB0RD_1LC0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RF_1LE0RC_1LB0LD_1RC0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1998_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LF_1RE0RC_1RB1LB_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RF_1LE0LC_1LB1RB_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1998_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LF_1RE0RG_1RB0RD_1LC1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RF_1LE0LG_1LB0LD_1RC1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1998_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LF_1RE1RA_0LD0RD_1LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RF_1LE1LA_0RD0LD_1RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1998_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LF_1RE1RA_1RB0RD_1LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RF_1LE1LA_1LB0LD_1RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
