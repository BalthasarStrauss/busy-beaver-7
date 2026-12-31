(* SBC7_11542.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11542) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11542_00 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB0LD_0RA0RF_1LB0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11542_01 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB0LE_0RA0RF_1LB0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11542_02 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB0LF_0RA0RF_1LB0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11542_03 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB0LF_0RA0RF_1LB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_11542_04 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB0RA_0RA0RF_1LB0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11542_05 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB0RA_0RA0RF_1LB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_11542_06 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB0RA_0RA0RF_1LB1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11542_07 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB1LB_0RA0RF_1LB0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11542_08 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB1LB_0RA0RF_1LB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11542_09 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB1RB_0RA0RF_1LB0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11542_10 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1LB1RB_0RA0RF_1LB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_11542_11 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1RA1LB_0RA0RF_1LB0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_11542_12 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_1RA1LB_0RA0RF_1LB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11542_13 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RD1LB_0RA0LG_0RF---_1RC0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11542_14 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RD1LB_0RA0LG_0RF---_1RC0RD_0LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
