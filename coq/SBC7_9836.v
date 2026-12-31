(* SBC7_9836.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9836) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9836_00 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LB_1LB1RB_0LA0RD_0LE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0RB_1RB1LB_0RA0LD_0RE1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9836_01 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RA_1RE0LA_0LD1RA_0LG---_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9836_02 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA---_0LG1RG_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9836_03 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA---_1LD1RG_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9836_04 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA0LB_0LE1RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9836_05 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA0LG_0LE1RE_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9836_06 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA0LG_0LE1RF_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9836_07 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA1LB_0LB0LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9836_08 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA1LG_0LB0LD_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_9836_09 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RC_1LB0LF_0LA0LC_0LG0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LC_1RB0RF_0RA0RC_0RG0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9836_10 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1LB0LG_1LA0LA_0LB1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1RB0RG_1RA0RA_0RB1RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9836_11 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1LB0RC_1LA0LA_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1RB0LC_1RA0RA_0RB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9836_12 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1LB0RC_1LA1LC_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1RB0LC_1RA1RC_0RB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9836_13 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1LB0RC_1LA1LG_0LB1LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1RB0LC_1RA1RG_0RB1RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9836_14 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1LB1LC_1LA0LA_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1RB1RC_1RA0RA_0RB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.
