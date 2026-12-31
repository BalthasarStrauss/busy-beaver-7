(* SBC7_12087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_12087_00 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE0LD_1LB1RA_---0RD_1LG1LE_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE0RD_1RB1LA_---0LD_1RG1RE_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12087_01 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE0LD_1LB1RA_---0RD_1LG1LE_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE0RD_1RB1LA_---0LD_1RG1RE_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_12087_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE0LD_1LB1RA_---0RD_1LG1LE_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE0RD_1RB1LA_---0LD_1RG1RE_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12087_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LB_1LC0LG_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RB_1RC0RG_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12087_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LB_1LC1LB_1LG0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RB_1RC1RB_1RG0LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12087_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LB_1LC1LB_1LG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RB_1RC1RB_1RG0LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12087_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LB_1LC1LE_1LG0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RB_1RC1RE_1RG0LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12087_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LB_1LC1LE_1LG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RB_1RC1RE_1RG0LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12087_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LB_1LC1LE_1LG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RB_1RC1RE_1RG0LA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12087_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LB_1LC1LG_1LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RB_1RC1RG_1RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12087_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LG_1LC1LB_1LE0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RG_1RC1RB_1RE0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12087_11 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LG_1LC1LB_1LE0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RG_1RC1RB_1RE0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12087_12 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LG_1LC1LB_1LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RG_1RC1RB_1RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12087_13 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LG_1LC1LE_1LE0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RG_1RC1RE_1RE0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12087_14 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LG_1LC1LE_1LE0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RG_1RC1RE_1RE0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
