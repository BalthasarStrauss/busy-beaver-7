(* SBC7_11664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11664_00 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RB_0LA0RA_0LF---_0LD1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1LB_0RA0LA_0RF---_0RD1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11664_01 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RB_0LA1LF_0RD0LC_0LG---_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1LB_0RA1RF_0LD0RC_0RG---_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_02 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC0RF_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_03 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC0RF_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_04 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC0RF_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_05 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC1LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_06 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC1LD_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_07 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC1LD_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_08 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC1LD_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_09 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC1LD_0RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_10 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC1LD_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_11 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC1LD_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11664_12 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC1LD_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11664_13 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LC1LD_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11664_14 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_1RE0LB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [0;0] [0;0] [1;0] [0;0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;1;0;0] 15000%N. Qed.
