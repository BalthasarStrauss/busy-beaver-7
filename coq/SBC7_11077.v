(* SBC7_11077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11077_00 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF1RD_1LE1LE_1RF0LB_---1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11077_01 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF1RD_1LE1LE_1RF0LB_---1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11077_02 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF1RD_1LE1LE_1RF0LB_---1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11077_03 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF1RD_1LE1LE_1RF0LB_---1RG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11077_04 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RG0LB_0LE0RC_1RF1LD_0RA---_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11077_05 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RG0LB_0LE0RC_1RF1RB_0RA---_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11077_06 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RG0LD_1RF1LE_0LD0LE_0RA---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11077_07 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RG0LD_1RF1LE_0LD1LF_0RA---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11077_08 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RG0LD_1RF1LE_0LD1RC_0RA---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11077_09 : ~halts (TM_from_str "1RB1RC_1LA1LD_1LB0LB_1LC1LE_1RF---_0RD0RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_1RB0RB_1RC1RE_1LF---_0LD0LG_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11077_10 : ~halts (TM_from_str "1RB1RC_1LA1LD_1LB1LB_0LC1LE_1RF---_1LC0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_1RB1RB_0RC1RE_1LF---_1RC0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11077_11 : ~halts (TM_from_str "1RB1RC_1LA1LD_1LE1LB_0LC1LE_1RF---_1LC0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_1RE1RB_0RC1RE_1LF---_1RC0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_11077_12 : ~halts (TM_from_str "1RB1RC_1LA1LD_1LE1RD_1LE0RA_1LF0LE_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_1RE1LD_1RE0LA_1RF0RE_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11077_13 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RD0LA_1LE0RA_1LF0LE_1LB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_1LD0RA_1RE0LA_1RF0RE_1RB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11077_14 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RD1LB_0LC1LE_1RF---_1LC0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_1LD1RB_0RC1RE_1LF---_1RC0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
