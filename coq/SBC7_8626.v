(* SBC7_8626.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8626) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8626_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RA1RE_0LA1LB_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8626_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RA1RE_0LA1RF_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8626_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RA1RE_0LF0LF_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8626_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RA1RG_0LA1RF_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8626_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RD1LE_0LA0RG_0RE1RB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8626_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RD1LE_0LA1RF_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8626_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RD1LE_0LA1RF_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8626_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LA1LE_0LA0LG_0RC1RF_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RA1RE_0RA0RG_0LC1LF_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8626_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LA1LE_0LA0LG_0RC1RF_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RA1RE_0RA0RG_0LC1LF_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8626_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LA1LE_0LA0LG_0RC1RF_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RA1RE_0RA0RG_0LC1LF_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8626_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LA1LE_0LA0LG_0RC1RF_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RA1RE_0RA0RG_0LC1LF_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8626_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LA1RE_0LA0LG_0RC1RF_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RA1LE_0RA0RG_0LC1LF_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8626_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LA1RE_0LA0LG_0RC1RF_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RA1LE_0RA0RG_0LC1LF_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8626_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA---_0LF0RC_0RC0LD_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA---_0RF0LC_0LC0RD_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8626_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA---_0LF0RC_0RC0LD_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA---_0RF0LC_0LC0RD_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
