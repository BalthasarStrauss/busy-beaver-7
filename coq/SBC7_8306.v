(* SBC7_8306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8306_00 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0LB_1LE1RG_1RF0LA_---1LE_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD0RB_1RE1LG_1LF0RA_---1RE_0LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_8306_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0LD_1RE0RA_1LF0RB_0LB0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_8306_02 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0LD_1RE0RA_1LF0RB_0RF1LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_8306_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0LD_1RE0RA_1RF0RB_0LG---_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8306_04 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LA_0LE1RF_0LA0LA_0RG0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_8306_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LA_0LE1RF_0LA0LA_0RG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8306_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LA_0LE1RF_0LA0LA_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8306_07 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LA_0LE1RF_0LA0RD_0RG0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8306_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LA_0LE1RF_0LA0RD_0RG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8306_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LA_0LE1RF_0LA0RD_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8306_10 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LA_0LE1RF_1RD0LA_0RG0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8306_11 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LA_0LE1RF_1RD0LA_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8306_12 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1RF_1LA0RC_---1LB_1LG1RA_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8306_13 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1RF_1LA0RC_---1LB_1LG1RA_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8306_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RC_0RB0RA_1LF0RB_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LC_0LB0LA_1RF0LB_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
