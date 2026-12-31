(* SBC7_8411.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8411) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8411_00 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RF_1LA0LE_1LC1LD_0RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8411_01 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RF_1LA0LE_1LC1LD_0RB0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8411_02 : ~halts (TM_from_str "1RB1LD_1RC1RC_0LA1RE_0LF0RC_0RD0RF_1LC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8411_03 : ~halts (TM_from_str "1RB1LD_1RC1RC_0LD---_1LE0LA_1RF1LE_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8411_04 : ~halts (TM_from_str "1RB1LD_1RC1RC_0LD---_1LE0LA_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8411_05 : ~halts (TM_from_str "1RB1LD_1RC1RC_0LD---_1RE0LA_1RF1LE_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8411_06 : ~halts (TM_from_str "1RB1LD_1RC1RC_0LD---_1RE0LA_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8411_07 : ~halts (TM_from_str "1RB1LD_1RC1RC_0RD1RF_0LE0RA_1LF0LG_1RD1LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8411_08 : ~halts (TM_from_str "1RB1LD_1RC1RC_0RD1RF_0LE0RA_1LF1LG_1RD1LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8411_09 : ~halts (TM_from_str "1RB1LD_1RC1RC_0RD1RF_0LE1RC_1LA0RD_0RE0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8411_10 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RA_0LG0LE_1LF---_0LA1LC_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0LA_0RG0RE_1RF---_0RA1RC_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8411_11 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RA_0LG0LE_1LF---_0RF1LC_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0LA_0RG0RE_1RF---_0LF1RC_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8411_12 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RA_0LG0LE_1LF---_1LA1LC_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0LA_0RG0RE_1RF---_1RA1RC_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8411_13 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LD0RF_1RE0LD_0LA0RB_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8411_14 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LD0RF_1RE0LD_0LA0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
