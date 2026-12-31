(* SBC7_9531.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9531) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9531_00 : ~halts (TM_from_str "1RB1LE_1LC1LD_---1RD_0LG0RE_1LF1RB_0LA1RG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_---1LD_0RG0LE_1RF1LB_0RA1LG_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9531_01 : ~halts (TM_from_str "1RB1LE_1LC1LD_---1RD_1RA0LB_1RF1LE_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9531_02 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LA0RD_1RF0RE_0LF1LG_0RB0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RA0LD_1LF0LE_0RF1RG_0LB0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9531_03 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LF0RB_1RD0RE_1LF1RB_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RF0LB_1LD0LE_1RF1LB_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9531_04 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LF1RD_---0RE_1LF1RB_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RF1LD_---0LE_1RF1LB_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9531_05 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LG1RD_---0RE_1LF1RB_0LA0RG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RG1LD_---0LE_1RF1LB_0RA0LG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9531_06 : ~halts (TM_from_str "1RB1LE_1LC1LD_0RD0RD_1LF1RE_0RC1LA_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0LD0LD_1RF1LE_0LC1RA_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9531_07 : ~halts (TM_from_str "1RB1LE_1LC1LD_1LA0LB_1RG0RE_1LB0LF_0RD---_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_1RA0RB_1LG0LE_1RB0RF_0LD---_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9531_08 : ~halts (TM_from_str "1RB1LE_1LC1LD_1LA0LB_1RG0RE_1LB0LF_0RD---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_1RA0RB_1LG0LE_1RB0RF_0LD---_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9531_09 : ~halts (TM_from_str "1RB1LE_1LC1LD_1LA1RD_0LG0RE_1LF1RB_0LB---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_1RA1LD_0RG0LE_1RF1LB_0RB---_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9531_10 : ~halts (TM_from_str "1RB1LE_1LC1LD_1LG0LD_1LE0RA_1RD0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_1RG0RD_1RE0LA_1LD0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9531_11 : ~halts (TM_from_str "1RB1LE_1LC1LD_1RA0LD_1LE1RF_0LF0LG_1LA0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_1LA0RD_1RE1LF_0RF0RG_1RA0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9531_12 : ~halts (TM_from_str "1RB1LE_1LC1LD_1RG1LD_1RA1RE_---0RF_0RG0LB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9531_13 : ~halts (TM_from_str "1RB1LE_1LC1LE_---1LD_1LA1RF_0LG0RD_1LG1RA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RE_---1RD_1RA1LF_0RG0LD_1RG1LA_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=1 *)
Lemma sbc7_9531_14 : ~halts (TM_from_str "1RB1LE_1LC1LE_0RB0RD_1RF1LB_0LD0LG_1RG1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RE_0LB0LD_1LF1RB_0RD0RG_1LG1LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
