(* SBC7_11047.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11047) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11047_00 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_1RG0LE_1LF0RA_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_1LG0RE_1RF0LA_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11047_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LD1LC_1RD1RE_0RG0RF_1RB0RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11047_02 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LD1LC_1RD1RE_1RG0RF_1RB0RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11047_03 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE0RD_0LC0RG_1LF1RE_1RD0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11047_04 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE1LD_0LA0LE_1LF0RA_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RE1RD_0RA0RE_1RF0LA_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11047_05 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE1LD_0LB0LE_1LF0RA_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RE1RD_0RB0RE_1RF0LA_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11047_06 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE1LD_0LB0LE_1LF1RD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RE1RD_0RB0RE_1RF1LD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11047_07 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE1LD_0LE0LE_1LF0RA_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RE1RD_0RE0RE_1RF0LA_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11047_08 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE1LD_0RD0LE_1LF0RA_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RE1RD_0LD0RE_1RF0LA_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11047_09 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE1LD_1RB0LE_1LF0RA_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RE1RD_1LB0RE_1RF0LA_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11047_10 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE1LD_1RB0LE_1LF0RD_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RE1RD_1LB0RE_1RF0LD_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11047_11 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE1LD_1RG0LE_1LF0RA_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RE1RD_1LG0RE_1RF0LA_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11047_12 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE1RD_1LE0RA_---0LF_0LB0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RE1LD_1RE0LA_---0RF_0RB0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_11047_13 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LE1RD_1LE1RF_---0LF_0LB0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RE1LD_1RE1LF_---0RF_0RB0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11047_14 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LF0LD_1LE1RE_1LC0LG_1LB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RF0RD_1RE1LE_1RC0RG_1RB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
