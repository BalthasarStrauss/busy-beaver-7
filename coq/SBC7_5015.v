(* SBC7_5015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5015_00 : ~halts (TM_from_str "1RB0RB_1LC1RD_1RG1RB_1LE---_0RG0LF_0LB0RB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5015_01 : ~halts (TM_from_str "1RB0RB_1LC1RE_---0LD_1LA1LF_1RB0RA_0LE0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_---0RD_1RA1RF_1LB0LA_0RE0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5015_02 : ~halts (TM_from_str "1RB0RB_1LC1RE_---0LD_1LA1LF_1RB0RE_0LE0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_---0RD_1RA1RF_1LB0LE_0RE0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5015_03 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD0LB_0LE1LD_1RA1RF_1RG0RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5015_04 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD0LC_1LE1LF_0RB1LA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD0RC_1RE1RF_0LB1RA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5015_05 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD0RA_1LE1LF_0RB1RF_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD0LA_1RE1RF_0LB1LF_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5015_06 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD0RA_1RE1LF_0RB0LC_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD0LA_1LE1RF_0LB0RC_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5015_07 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD0RA_1RE1LF_0RB1RF_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD0LA_1LE1RF_0LB1LF_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5015_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LB_1LE1LF_0RB1LA_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD1RB_1RE1RF_0LB1RA_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5015_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LB_1RE1LF_0RB1LA_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD1RB_1LE1RF_0LB1RA_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5015_10 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RA1RE_0RF0RA_0RG0LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5015_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RA1RE_0RF0RA_0RG0LB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5015_12 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RA1RE_0RF0RA_0RG0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5015_13 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RA1RE_0RF0RA_0RG0LB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5015_14 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RA1RE_0RF0RA_0RG0LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
