(* SBC7_4079.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4079) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4079_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE0LD_1LB0LF_0RF---_1RB0LB_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RE0RD_1RB0RF_0LF---_1LB0RB_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4079_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE0LD_1LB1LG_0RF---_0LG0LB_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RE0RD_1RB1RG_0LF---_0RG0RB_0LA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4079_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE0LD_1LB1LG_0RF---_1RB0LB_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RE0RD_1RB1RG_0LF---_1LB0RB_0LA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4079_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE0RD_---0RB_1RF1RB_1LA0RC_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4079_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE0RD_---0RB_1RF1RB_1LA0RC_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4079_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE1RD_0RB0RD_1LA0LB_0RC---_1LF1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4079_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE1RD_0RB0RD_1LA0LB_0RC---_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4079_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE1RD_0RB0RD_1LA0LB_0RC---_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4079_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE1RD_0RB0RD_1LA0LB_0RC---_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4079_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE1RD_0RB0RD_1LA0LB_0RC---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4079_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE1RD_0RB0RD_1LA0LB_0RC---_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4079_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE1RD_0RB0RD_1LA0LB_1LA---_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4079_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0RD_---1RE_0RB0RE_1LA0LB_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4079_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0RD_0LG0RE_0RB---_1LA0LB_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4079_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0RD_0RB0RE_0LD---_1LA1LB_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
