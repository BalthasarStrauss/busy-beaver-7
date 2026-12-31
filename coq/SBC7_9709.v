(* SBC7_9709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9709_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_0RE1LA_1RC1RE_0LA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_0LE1RA_1LC1LE_0RA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9709_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1LA1LA_1RC1RE_0LA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1RA1RA_1LC1LE_0RA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9709_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1LA1LA_1RC1RE_0LC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1RA1RA_1LC1LE_0RC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9709_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1LA1LA_1RC1RE_0RC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1RA1RA_1LC1LE_0LC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9709_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1LA1RB_1LD1RE_0LA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1RA1LB_1RD1LE_0RA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9709_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1RC1LA_1RC1RE_0LA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1LC1RA_1LC1LE_0RA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9709_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LC_1RB0LB_1RG0RF_0LB---_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RC_1LB0RB_1LG0LF_0RB---_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9709_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LC_1RB0RA_1RG0RF_0LB---_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RC_1LB0LA_1LG0LF_0RB---_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9709_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1RC_0RC0LE_1RA0LC_---0LG_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9709_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1RC_1RF0LE_1RA0LC_---0LG_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9709_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LE1RD_0RC0RG_0LA0RB_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RE1LD_0LC0LG_0RA0LB_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9709_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LE1RD_0RC1LB_0LA0RD_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RE1LD_0LC1RB_0RA0LD_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_9709_12 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LE1RD_0RC1LB_0LA0RD_0LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RE1LD_0LC1RB_0RA0LD_0RG---_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9709_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1RE0LD_1RE0RB_1RF1RG_1LA0LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9709_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1RE0RD_0LC0RE_1RF1RG_1LA0LF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.
