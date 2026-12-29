(* SBC7_5884.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5884) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5884_00 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RA_0LA0RG_0LF---_1LD0LD_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5884_01 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RA_0LA0RG_0LF---_1RC0LD_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5884_02 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RB_0LA0RA_0LF---_1LG0LD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD1LB_0RA0LA_0RF---_1RG0RD_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5884_03 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RB_0LA0RA_0LF---_1LG0LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD1LB_0RA0LA_0RF---_1RG0RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5884_04 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RF_0LA1LA_0LC0LD_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5884_05 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LC_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5884_06 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LC_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5884_07 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LC_0RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5884_08 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LC_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5884_09 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LC_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5884_10 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LC_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5884_11 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LC_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5884_12 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LF_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5884_13 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LF_0RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5884_14 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
