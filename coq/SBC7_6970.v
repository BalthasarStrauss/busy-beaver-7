(* SBC7_6970.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6970) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_00 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD1RF_1LA---_1RC0LA_0RG0RD_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6970_01 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD1RF_1LA0RB_---0LA_0RG0RD_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6970_02 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD1RF_1LA0RB_---0LA_0RG0RD_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6970_03 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD1RF_1LA0RB_---0LA_0RG0RD_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6970_04 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD1RF_1LA0RB_---0LA_0RG0RD_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_05 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD1RF_1LE---_1RC0LA_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_06 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD1RF_1LE---_1RC0LA_0RG1RD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_07 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0LG_---0LF_1LC0LD_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0RG_---0RF_1RC0RD_0LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_08 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_---0LF_1LC1RG_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0RF_1RC1LG_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_09 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_---0LF_1LG0LD_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0RF_1RG0RD_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_10 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_---0LF_1LG0LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0RF_1RG0RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_11 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_---0LF_1LG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0RF_1RG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_12 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_---0LF_1LG0LD_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0RF_1RG0RD_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_13 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_---0LF_1LG0LD_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0RF_1RG0RD_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6970_14 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RD_0LA0RB_---0RF_0LG1LF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0LF_0RG1RF_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
