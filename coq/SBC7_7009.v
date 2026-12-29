(* SBC7_7009.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7009) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7009_00 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_1LE0RC_1LA0LD_1RD0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7009_01 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_1LE0RC_1RA0LD_1RD0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7009_02 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_1LE1LE_1LA0LD_1RB0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7009_03 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_1LE1LE_1RA0LD_1RB0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7009_04 : ~halts (TM_from_str "1RB1LA_0RC1RG_0LD0LC_1LE---_1RB1LF_0LG1LA_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7009_05 : ~halts (TM_from_str "1RB1LA_0RC1RG_0LD0LC_1LE---_1RB1LF_0LG1RA_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7009_06 : ~halts (TM_from_str "1RB1LA_0RC1RG_0LD0RA_1LE---_1LA0LF_1LB0LC_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7009_07 : ~halts (TM_from_str "1RB1LA_0RC1RG_0LD0RA_1LE---_1RA0LF_1LB0LC_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7009_08 : ~halts (TM_from_str "1RB1LA_0RC1RG_0RD0LF_1LE---_0LA0LB_1LF0LG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7009_09 : ~halts (TM_from_str "1RB1LA_0RC1RG_0RD0LF_1LE---_0LA0RB_1LF0LG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7009_10 : ~halts (TM_from_str "1RB1LA_0RC1RG_0RD0LF_1LE---_0LA0RB_1LF0LG_1LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001001 d1=001000 d1a=- *)
Lemma sbc7_7009_11 : ~halts (TM_from_str "1RB1LA_0RC1RG_0RD0LG_1RE0RA_0RF---_1LG1LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LG_0LD0RG_1LE0LA_0LF---_1RG1RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;0;1] [0;0;1;0;0;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7009_12 : ~halts (TM_from_str "1RB1LA_0RC1RG_0RD0RB_0RE0LE_1LF---_1LC0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7009_13 : ~halts (TM_from_str "1RB1LA_0RC1RG_0RD0RB_0RE0LE_1LF---_1LC0RA_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7009_14 : ~halts (TM_from_str "1RB1LA_0RC1RG_0RD0RB_0RE0LE_1LF---_1LC0RB_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.
