(* SBC7_332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_332_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE1RE_1LG1LF_0LB1RB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE1LE_1RG1RF_0RB1LB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_332_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE1RE_1LG1LF_1RE0LB_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE1LE_1RG1RF_1LE0RB_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_332_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE1RG_1LF1LC_1LA0RC_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE1LG_1RF1RC_1RA0LC_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_332_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE1RG_1RB1LF_0LB1LA_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE1LG_1LB1RF_0RB1RA_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_332_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE1RG_1RB1LF_0LB1LA_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE1LG_1LB1RF_0RB1RA_1RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_332_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE1RG_1RB1LF_0LB1LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE1LG_1LB1RF_0RB1RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_332_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE1RG_1RC1LF_0LB1LA_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE1LG_1LC1RF_0RB1RA_1RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_332_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RC_0LE1RB_0RB1LF_0LG1LA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LC_0RE1LB_0LB1RF_0RG1RA_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_332_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RC_0LE1RF_1RB0LB_0RA0RG_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_332_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RE_0LE0LC_0LG0LF_1LC0RG_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LE_0RE0RC_0RG0RF_1RC0LG_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_332_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RE_0LE0LC_0LG0LF_1LC0RG_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LE_0RE0RC_0RG0RF_1RC0LG_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_332_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RE_1RE0RF_0RG1LB_0LG0RE_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_332_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0LF_0LG1LA_0RB1LD_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LF_0RE0RF_0RG1RA_0LB1RD_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_332_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0RG_0LF0LF_1RA1LD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11011 *)
Lemma sbc7_332_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0RG_0LF0LF_1RA1RC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.
