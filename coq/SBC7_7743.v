(* SBC7_7743.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7743) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7743_00 : ~halts (TM_from_str "1RB1LC_1LA1LG_1LD---_0RE0LF_1LF1RD_0LB0RC_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1RD---_0LE0RF_1RF1LD_0RB0LC_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7743_01 : ~halts (TM_from_str "1RB1LC_1LA1LG_1LD0RG_1RE1LD_0RF1RF_1RA0RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7743_02 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RA0LD_1LE0LA_0RF1RE_1LB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1LA0RD_1RE0RA_0LF1LE_1RB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7743_03 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD---_0RF0LE_0LB0RC_1LE1LC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD---_0LF0RE_0RB0LC_1RE1RC_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7743_04 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD---_0RF0LE_0LB0RC_1LE1LC_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD---_0LF0RE_0RB0LC_1RE1RC_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7743_05 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD---_0RF0LE_0LB0RC_1LE1RD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD---_0LF0RE_0RB0LC_1RE1LD_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7743_06 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD---_0RF0LE_0LB0RC_1LE1RD_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD---_0LF0RE_0RB0LC_1RE1LD_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7743_07 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD0LB_1RF0LE_---0LC_1LC0RG_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD0RB_1LF0RE_---0RC_1RC0LG_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7743_08 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD0LF_0RE1RD_1LB1LE_1LD0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD0RF_0LE1LD_1RB1RE_1RD0RA_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7743_09 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD0RG_1RE1LD_0RF1RF_1RA0RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7743_10 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD1LC_0RE1RE_0RF0RD_0RB0LB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7743_11 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD1LC_0RE1RE_0RF0RD_0RB0LB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7743_12 : ~halts (TM_from_str "1RB1LC_1LA1RA_0LD0RF_1LE1RD_0LB1LG_---1RC_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LA_0RD0LF_1RE1LD_0RB1RG_---1LC_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7743_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LB1LD_0RE0LA_---0RF_1LA1RG_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RB1RD_0LE0RA_---0LF_1RA1LG_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7743_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LB1LD_0RE0LA_---0RF_1LA1RG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RB1RD_0LE0RA_---0LF_1RA1LG_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.
