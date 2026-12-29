(* SBC7_3502.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3502) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3502_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RD_1LA0RC_1LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LD_1RA0LC_1RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3502_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA0RF_1LA1LE_1RA1RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3502_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LA_1LD0RC_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3502_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LA_1LD0RC_0RB0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3502_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0LA_0RB1RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3502_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0LA_0RB1RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3502_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0LB_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3502_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0LB_0RB0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3502_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0LE_0RB1RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3502_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0LE_0RB1RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3502_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0LF_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3502_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0LF_0RB0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3502_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0LG_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3502_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0RC_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3502_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_0LA1LF_1LD0RC_0RB0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.
