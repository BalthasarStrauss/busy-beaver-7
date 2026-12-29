(* SBC7_7712.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7712) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_7712_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_1LF0RE_0LE1RB_1RF1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_1RF0LE_0RE1LB_1LF1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_7712_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_1LF0RE_1LA1RB_1RF1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_1RF0LE_1RA1LB_1LF1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7712_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_0RC1RD_1LB0LF_1LC1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_0LC1LD_1RB0RF_1RC1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7712_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LG0LF_---0LC_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RG0RF_---0RC_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7712_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LG0LF_---0LC_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RG0RF_---0RC_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7712_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LF_0LE1RD_1RB0RB_0LC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RF_0RE1LD_1LB0LB_0RC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_7712_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LF_0RE1RE_1LE1RB_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RF_0LE1LE_1RE1LB_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7712_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LF_1LE1RD_1LC1RB_0LC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RF_1RE1LD_1RC1LB_0RC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7712_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LF_1RE1RD_1LA1LB_0LC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RF_1LE1LD_1RA1RB_0RC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7712_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD---_0RE1RD_1LE1LF_1LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD---_0LE1LD_1RE1RF_1RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7712_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD---_1LE1RB_1RF1LG_1LE1RF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD---_1RE1LB_1LF1RG_1RE1LF_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7712_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LA_1LE0RE_1LF1RD_1LG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RA_1RE0LE_1RF1LD_1RG---_1RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7712_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LF_0RE0RB_1RA1LF_1RG---_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;0;0;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7712_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB---_0RE1RD_1LE1LF_1LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB---_0LE1LD_1RE1RF_1RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_7712_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LE_1LB0RE_1LF0RA_0LG---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RE_1RB0LE_1RF0LA_0RG---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.
