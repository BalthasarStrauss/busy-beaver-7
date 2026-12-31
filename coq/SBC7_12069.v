(* SBC7_12069.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12069) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12069_00 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE0LD_0RB---_1RF0LG_1LF0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE0RD_0LB---_1LF0RG_1RF0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12069_01 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE0LD_0RB---_1RF0LG_1LF0RA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE0RD_0LB---_1LF0RG_1RF0LA_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_12069_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE0LD_1RC0RC_0LF0LB_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE0RD_1LC0LC_0RF0RB_1LF0LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_12069_03 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_0LB0LF_0LF0LB_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_0RB0RF_0RF0RB_1LF0LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_12069_04 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_0LB0LF_0LF0RC_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_0RB0RF_0RF0LC_1LF0LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_12069_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_0LB0LF_1LF0LB_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_0RB0RF_1RF0RB_1LF0LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_12069_06 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_0LB0LF_1LF0RC_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_0RB0RF_1RF0LC_1LF0LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_12069_07 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_0LB0LF_1RC0LB_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_0RB0RF_1LC0RB_1LF0LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_12069_08 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_0LB0LF_1RC0RC_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_0RB0RF_1LC0LC_1LF0LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_12069_09 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_0LB0RF_0LF0RC_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_0RB0LF_0RF0LC_1LF0LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12069_10 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_1LE---_1RF0LG_0LG0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_1RE---_1LF0RG_0RG0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12069_11 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_1LE---_1RF0LG_1LF0RA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_1RE---_1LF0RG_1RF0LA_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12069_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_1LE---_1RF0LG_1LF0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_1RE---_1LF0RG_1RF0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12069_13 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_1LE---_1RF0LG_1LF0RA_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_1RE---_1LF0RG_1RF0LA_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12069_14 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_1LE---_1RF0LG_1LF0RA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_1RE---_1LF0RG_1RF0LA_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
