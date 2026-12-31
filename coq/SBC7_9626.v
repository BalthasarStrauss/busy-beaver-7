(* SBC7_9626.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9626) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9626_00 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RF_0LE---_0LC1LA_0RG0RC_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9626_01 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RF_0LE---_0RG1LA_0RG0RC_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9626_02 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RF_0LE---_1RB0LA_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9626_03 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RF_1LE---_1RB0LA_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9626_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RG_0LA---_1RC0LF_0LA1RA_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9626_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RG_0LA0LE_1RB0LF_---0LA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9626_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RG_0RE---_0LF0LF_0LA1RA_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_9626_07 : ~halts (TM_from_str "1RB1LE_1RC1LC_0RD0RE_1LE---_1LF1RB_1LG0LF_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_0LD0LE_1RE---_1RF1LB_1RG0RF_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9626_08 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RA_1LA0LD_0LF0LG_1RB0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LA_1RA0RD_0RF0RG_1LB0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9626_09 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RA_1LA0LD_0LF1LG_1RB0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LA_1RA0RD_0RF1RG_1LB0RC_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9626_10 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_0LA0LA_1LF0LG_1LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_0RA0RA_1RF0RG_1RD0RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9626_11 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_0LA0LA_1LF1RB_0RB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_0RA0RA_1RF1LB_0LB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9626_12 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_0LA0LA_1LF1RB_1LD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_0RA0RA_1RF1LB_1RD0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9626_13 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_0LA0LA_1LF1RB_1LD0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_0RA0RA_1RF1LB_1RD0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100111 d1a=1 *)
Lemma sbc7_9626_14 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD1RF_1RE0LD_0LA0RF_0RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.
