(* SBC7_6147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6147_00 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RE0LD_1LB0LE_0RA1RG_1LG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6147_01 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RE0LD_1LB0LE_0RA1RG_1RG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6147_02 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RE0LD_1LB0LF_0RA1RG_1LG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6147_03 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RE0LD_1LB0LG_0RA1RG_1LG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6147_04 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RE0LD_1LB0LG_0RA1RG_1RG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6147_05 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RE0LD_1LB0RA_0RA1RG_1RG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6147_06 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RE0LD_1LB1RB_0RA1RG_1LG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6147_07 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RE0LD_1LB1RB_0RA1RG_1RG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6147_08 : ~halts (TM_from_str "1RB0RF_0LC1RA_---1LD_0LE1LD_1RA0LA_1RG0RB_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6147_09 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LD1LC_1RE0LA_1RB---_1RG0RB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6147_10 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LD1LC_1RE0LE_1RB---_1RG0RB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6147_11 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LE0RD_1RE---_0RB1LF_0LG0LD_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RE0LD_1LE---_0LB1RF_0RG0RD_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6147_12 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD0LD_0RE0LG_1LB1RE_1RC0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6147_13 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD0LD_0RE1LB_1LB1RC_0LF0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6147_14 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD1LB_0RE0LF_1LB1RC_0LB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
