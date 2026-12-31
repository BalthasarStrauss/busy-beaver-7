(* SBC7_9716.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9716) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9716_00 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LA1RD_0RE0LG_1LC0RC_0RB0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RA1LD_0LE0RG_1RC0LC_0LB0RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9716_01 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LA1RD_0RE0RG_1LC0RC_0LD0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RA1LD_0LE0LG_1RC0LC_0RD0LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9716_02 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LG1RD_0RE---_0RF0LD_1LC1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RG1LD_0LE---_0LF0RD_1RC1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9716_03 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LG1RD_0RE---_0RF0RB_1LC1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RG1LD_0LE---_0LF0LB_1RC1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_9716_04 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LG1RD_0RE---_0RF0RC_1LC1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RG1LD_0LE---_0LF0LC_1RC1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9716_05 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LG1RD_0RE---_0RF0RF_1LC1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RG1LD_0LE---_0LF0LF_1RC1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9716_06 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LG1RD_0RE---_1LB0RF_1LC1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RG1LD_0LE---_1RB0LF_1RC1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9716_07 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LG1RD_0RE---_1LD0RF_1LC1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RG1LD_0LE---_1RD0LF_1RC1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_9716_08 : ~halts (TM_from_str "1RB1LF_0LC1LE_0RD1RC_1LA0RG_0LB0LA_1RG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0LD1LC_1RA0LG_0RB0RA_1LG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9716_09 : ~halts (TM_from_str "1RB1LF_0LC1LE_0RD1RC_1LE0RE_0LA0RC_0LG---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0LD1LC_1RE0LE_0RA0LC_0RG---_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9716_10 : ~halts (TM_from_str "1RB1LF_0LC1LE_1LD1RD_0RE1LA_1RC0LD_0LE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_1RD1LD_0LE1RA_1LC0RD_0RE0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9716_11 : ~halts (TM_from_str "1RB1LF_0LC1LE_1LE1RD_0RC0LE_0LA0RA_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_1RE1LD_0LC0RE_0RA0LA_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9716_12 : ~halts (TM_from_str "1RB1LF_0LC1LE_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9716_13 : ~halts (TM_from_str "1RB1LF_0LC1LE_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9716_14 : ~halts (TM_from_str "1RB1LF_0LC1LE_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
