(* SBC7_10404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10404_00 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_1RG0LE_1LG1RF_0RB---_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10404_01 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_0LE1LB_1RF0LA_0RA0LA_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10404_02 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_0LE1LB_1RF0LA_0RA0RF_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10404_03 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_0LE1LB_1RF0LA_0RA1RD_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10404_04 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_0LE1LB_1RF0LA_0RG0LA_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10404_05 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_0LE1LB_1RF0LA_0RG0LG_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10404_06 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_0LE1LB_1RF0LA_0RG1RD_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10404_07 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_0RE0RE_1LF1RB_1LA0RD_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_---0RD_0LE0LE_1RF1LB_1RA0LD_0RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10404_08 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LA0RE_1RF1RC_0RA0RE_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_10404_09 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LA0LD_0RA1LF_0LE1RA_1LC0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RA0RD_0LA1RF_0RE1LA_1RC0RC_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_10404_10 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LA0LD_0RA1LF_1RB1RA_1LC0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RA0RD_0LA1RF_1LB1LA_1RC0RC_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_10404_11 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LA0LD_0RE1LF_1RB1RA_1LC0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RA0RD_0LE1RF_1LB1LA_1RC0RC_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10404_12 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RA_0LB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LA_0RB0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10404_13 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RA_0LB0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LA_0RB0LD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10404_14 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RA_1LB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LA_1RB0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
