(* SBC7_9959.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9959) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1LE1LE_1LF0LG_1RB1RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---0RD_1RE1RE_1RF0RG_1LB1LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1LE1LE_1LF0LG_1RB1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---0RD_1RE1RE_1RF0RG_1LB1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1LE1LE_1LF0LG_1RB1RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---0RD_1RE1RE_1RF0RG_1LB1LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1LE1LE_1LF0LG_1RF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---0RD_1RE1RE_1RF0RG_1LF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1LE1LE_1LF0LG_1RF1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---0RD_1RE1RE_1RF0RG_1LF1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1RE1RE_0LA1RB_1LD0LG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---0RD_1LE1LE_0RA1LB_1RD0RG_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1RE1RE_0LA1RB_1LD0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---0RD_1LE1LE_0RA1LB_1RD0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_---1LD_1RE1RE_1RB0LA_0LD0LG_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---1RD_1LE1LE_1LB0RA_0RD0RG_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_---1LD_1RE1RE_1RB0LA_0LD0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_---1RD_1LE1LE_1LB0RA_0RD0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9959_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0LC_1LE0LA_1LF0RG_0RE---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RD0RC_1RE0RA_1RF0LG_0LE---_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9959_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LE0LD_0RB---_1RD1RG_0LG0LB_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RE0RD_0LB---_1LD1LG_0RG0RB_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9959_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LE0LD_0RB---_1RD1RG_0LG0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RE0RD_0LB---_1LD1LG_0RG0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9959_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LE0LD_0RB---_1RF1RG_0LG0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RE0RD_0LB---_1LF1LG_0RG0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LF0LD_1LE1LA_1LA0LG_0RD---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RF0RD_1RE1RA_1RA0RG_0LD---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9959_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LF0LD_1LE1LA_1LF0LG_0RD---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RF0RD_1RE1RA_1RF0RG_0LD---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
