(* SBC7_1192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_1192_00 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RE0LB_1LG0RF_0RA---_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_1192_01 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RE0LB_1RF1RF_0LF0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1192_02 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RE0LB_1RG0RF_0RA---_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_1192_03 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RE0LB_1RG0RF_0RA---_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1192_04 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RE0LB_1RG0RF_0RA---_0LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_1192_05 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RE0LB_1RG0RF_0RA---_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1192_06 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RF1RE_---1LA_0RG0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1192_07 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RF1RE_---1LA_0RG0RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1192_08 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RF1RE_---1LA_1LF0RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1192_09 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LG0RD_1RE0RA_1LF1RF_---1LB_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LD_1RG0LD_1LE0LA_1RF1LF_---1RB_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1192_10 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1192_11 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RD0LD_0RE1RF_1LF1RG_0LC---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1192_12 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1192_13 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RD1LB_0RE0LA_1LD1RF_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1192_14 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RD1LB_0RE0LA_1LD1RF_0RG---_1LG1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
