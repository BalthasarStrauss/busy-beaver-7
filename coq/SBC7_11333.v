(* SBC7_11333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_11333_00 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_0RE0LE_0RA1LF_0LB---_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA0RB_0LE0RE_0LA1RF_0RB---_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11333_01 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RC0RA_1LE0RF_1LB1LD_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LC0LA_1RE0LF_1RB1RD_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11333_02 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RC0RA_1LE0RF_1LB1LD_1RD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LC0LA_1RE0LF_1RB1RD_1LD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11333_03 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RD0LC_0LE0RA_1LB1LF_1LD0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LD0RC_0RE0LA_1RB1RF_1RD0RA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11333_04 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0LD_1LB0RF_1LC1LA_1RE0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0RD_1RB0LF_1RC1RA_1LE0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_11333_05 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0LD_1LB1RF_0LA0RD_0LF0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0RD_1RB1LF_0RA0LD_0RF0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11333_06 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC---_1LF0RF_0LB0LE_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC---_1RF0LF_0RB0RE_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11333_07 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC---_1LF0RF_0LB0LE_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC---_1RF0LF_0RB0RE_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11333_08 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC---_1LF0RF_0LB0LE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC---_1RF0LF_0RB0RE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11333_09 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC---_1LF0RF_0LB0LE_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC---_1RF0LF_0RB0RE_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11333_10 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC---_1LF0RF_0LB0LE_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC---_1RF0LF_0RB0RE_0RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_11333_11 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC---_1LF1LC_0LB0LE_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC---_1RF1RC_0RB0RE_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11333_12 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC---_1LF1LC_0LB0LE_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC---_1RF1RC_0RB0RE_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_11333_13 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC---_1LF1LC_0LB0LE_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC---_1RF1RC_0RB0RE_0RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11333_14 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC0LA_1LF0RF_0LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC0RA_1RF0LF_0RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
