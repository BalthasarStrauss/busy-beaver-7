(* SBC7_2050.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2050) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2050_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB---_0RE0RA_1RF0LG_1LG1RF_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB---_0LE0LA_1LF0RG_1RG1LF_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=011111 d1a=011 *)
Lemma sbc7_2050_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LA_1LB1RE_0RB1RF_1LC0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RA_1RB1LE_0LB1LF_1RC0LG_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;1;1;1] [1;0;1;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_2050_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LC_0RE0RE_1RF---_1RG0RB_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_2050_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LC_0RE0RE_1RF---_1RG1RG_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2050_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RE1RA_0RF1LG_0LA---_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LE1LA_0LF1RG_0RA---_0RG1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2050_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RE1RA_1RB0LF_0LG---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LE1LA_1LB0RF_0RG---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2050_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RE1RA_1RB0LF_0LG---_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LE1LA_1LB0RF_0RG---_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2050_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RE1RA_1RB1LF_0LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LE1LA_1LB1RF_0RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2050_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RE1RA_1RB1LF_0LG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LE1LA_1LB1RF_0RG---_1RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2050_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RE1RA_1RB1LF_1LG---_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LE1LA_1LB1RF_1RG---_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2050_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RE1RA_1RF0LF_0LG---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LE1LA_1LF0RF_0RG---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2050_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RE1RE_1RB0LF_0LG---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LE1LE_1LB0RF_0RG---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2050_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RE1RE_1RB0LF_0LG---_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LE1LE_1LB0RF_0RG---_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2050_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LB_0RG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RB_0LG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2050_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LB_0RG0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RB_0LG0RF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.
