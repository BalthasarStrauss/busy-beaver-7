(* SBC7_9669.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9669) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9669_00 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0LD1LG_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RD1RG_0LG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_01 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0LD1LG_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RD1RG_0LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9669_02 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0LD1LG_0RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RD1RG_0LG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_03 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0LD1RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RD1LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_04 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0LD1RG_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RD1LG_0LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_05 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_06 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0LG1LE_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RG1RE_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_07 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0LG1LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RG1RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_08 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0RG1LE_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0LG1RE_0RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_09 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_1RF1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_1LF1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_10 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_1RF1LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_1LF1RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_11 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_1RF1LG_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_1LF1RG_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9669_12 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RG_0LD0RG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LG_0RD0LG_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9669_13 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RG_0LD1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LG_0RD1RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9669_14 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RG_0LD1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LG_0RD1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
