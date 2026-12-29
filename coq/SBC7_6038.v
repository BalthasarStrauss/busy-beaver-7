(* SBC7_6038.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6038) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6038_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE1LC_0RF---_1RG1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6038_01 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE1LC_0RF---_1RG1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6038_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE1LC_0RF---_1RG1RG_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6038_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE1LC_0RF---_1RG1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6038_04 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LD_1RE1LC_0RB0LF_---1LB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6038_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LE1LD_0RA---_1RG1LF_0LG1LC_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RE1RD_0LA---_1LG1RF_0RG1RC_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6038_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LE1LD_0RA---_1RG1LF_0LG1LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RE1RD_0LA---_1LG1RF_0RG1RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6038_07 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LE1LD_0RA---_1RG1LF_0LG1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RE1RD_0LA---_1LG1RF_0RG1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6038_08 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LE1LD_0RA---_1RG1LF_0LG1RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RE1RD_0LA---_1LG1RF_0RG1LG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6038_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF0LD_0LE---_0RB1LC_1RE0LE_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6038_10 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF0LD_0LE---_0RB1LC_1RE1LC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6038_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF0LD_0LE---_0RB1LC_1RE1LC_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6038_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF0LD_0LE---_0RB1LC_1RE1RD_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6038_13 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF0LD_0LE---_0RB1LC_1RE1RD_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6038_14 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF0RD_---0LE_0LC0RC_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RF0LD_---0RE_0RC0LC_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
