(* SBC7_12088.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12088) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12088_00 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LG_1LC1LE_1LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RG_1RC1RE_1RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12088_01 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LG_1LC1LE_1RE0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RG_1RC1RE_1LE0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12088_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LG_1LC1LE_1RE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RG_1RC1RE_1LE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12088_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LG_1LC1LG_1LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RG_1RC1RG_1RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12088_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0RA_1LC0LG_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0LA_1RC0RG_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12088_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0RA_1LC1LB_1LG0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0LA_1RC1RB_1RG0LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12088_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0RA_1LC1LB_1LG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0LA_1RC1RB_1RG0LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12088_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0RA_1LC1LG_1LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0LA_1RC1RG_1RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12088_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE1LG_1LC0LG_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE1RG_1RC0RG_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12088_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE1LG_1LC1LB_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE1RG_1RC1RB_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12088_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE1LG_1LC1LE_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE1RG_1RC1RE_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12088_11 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE1LG_1LC1LE_1RE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE1RG_1RC1RE_1LE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12088_12 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE1RB_1LC0LG_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE1LB_1RC0RG_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12088_13 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE1RB_1LC1LB_1LG0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE1LB_1RC1RB_1RG0LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12088_14 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE1RB_1LC1LB_1LG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE1LB_1RC1RB_1RG0LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.
