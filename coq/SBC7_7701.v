(* SBC7_7701.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7701) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7701_00 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LD1LF_0LE0RB_1RF1LG_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RD1RF_0RE0LB_1LF1RG_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7701_01 : ~halts (TM_from_str "1RB1LC_1LA0LC_0RB0LD_1LE0RE_0RF0LG_1RD1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0LB0RD_1RE0LE_0LF0RG_1LD1RF_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_7701_02 : ~halts (TM_from_str "1RB1LC_1LA0LD_0LB0LF_1LA0RE_1RF0RB_1RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_0RB0RF_1RA0LE_1LF0LB_1LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7701_03 : ~halts (TM_from_str "1RB1LC_1LA0LD_0LD1RE_1LE1RF_1RA0RA_0RG---_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7701_04 : ~halts (TM_from_str "1RB1LC_1LA0LD_0RB---_0LE1RF_0RB1LG_0RG0LA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_0LB---_0RE1LF_0LB1RG_0LG0RA_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7701_05 : ~halts (TM_from_str "1RB1LC_1LA0LD_0RB---_0LE1RF_1RF1LG_0RG0LA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_0LB---_0RE1LF_1LF1RG_0LG0RA_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_7701_06 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD---_1LB1LE_1RF0LC_0RC0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD---_1RB1RE_1LF0RC_0LC0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=011 *)
Lemma sbc7_7701_07 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD---_1LB1LE_1RF0LC_1RC0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD---_1RB1RE_1LF0RC_1LC0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_7701_08 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD---_1LB1LE_1RF0RG_0LE0RE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD---_1RB1RE_1LF0LG_0RE0LE_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_7701_09 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD---_1LB1LE_1RF0RG_0LE0RE_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD---_1RB1RE_1LF0LG_0RE0LE_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_7701_10 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD---_1LB1LE_1RF0RG_0RC0RE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD---_1RB1RE_1LF0LG_0LC0LE_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111101 d1=101101 d1a=1 *)
Lemma sbc7_7701_11 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD---_1LB1LE_1RF0RG_0RC0RE_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD---_1RB1RE_1LF0LG_0LC0LE_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_7701_12 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD---_1LB1LE_1RF0RG_0RD0RE_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD---_1RB1RE_1LF0LG_0LD0LE_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_7701_13 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD---_1LB1LE_1RF0RG_1LF0RE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD---_1RB1RE_1LF0LG_1RF0LE_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_7701_14 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD---_1LB1LE_1RF0RG_1RC0RE_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD---_1RB1RE_1LF0LG_1LC0LE_0LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.
