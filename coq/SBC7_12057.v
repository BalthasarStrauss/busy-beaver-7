(* SBC7_12057.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12057) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_12057_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0LB1LC_1RA---_1RB1RE_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_12057_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0LB1LC_1RA---_1RB1RE_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_12057_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0LB1LC_1RE1RA_1RE---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_12057_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0LB1LC_1RE1RA_1RE---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12057_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0LC---_0LF0LA_0RG0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE0RD_0RC---_0RF0RA_0LG0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12057_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0RB---_1RF0LB_0LB0RA_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE0RD_0LB---_1LF0RB_0RB0LA_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12057_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0RB---_1RF0LB_1LF0RA_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE0RD_0LB---_1LF0RB_1RF0LA_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_12057_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_1LB0LG_0RF0LF_---1RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_12057_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_1LB0LG_0RF1RB_---1RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12057_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE1LD_1LE---_1RF0LB_0LB0RA_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE1RD_1RE---_1LF0RB_0RB0LA_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12057_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE1LD_1LE---_1RF0LB_0LB0RA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE1RD_1RE---_1LF0RB_0RB0LA_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12057_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE1LD_1LE---_1RF0LB_1LF0RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE1RD_1RE---_1LF0RB_1RF0LA_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12057_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE1LD_1LE---_1RF0LB_1LF0RA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE1RD_1RE---_1LF0RB_1RF0LA_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12057_13 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE1LD_1LE---_1RF0LB_1LF0RA_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE1RD_1RE---_1LF0RB_1RF0LA_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12057_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE1LD_1LE---_1RF0LB_1LF0RA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE1RD_1RE---_1LF0RB_1RF0LA_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
