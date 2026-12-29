(* SBC7_1331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1331_00 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD1RC_1LE1LF_0LA1LE_0RB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0RD1LC_1RE1RF_0RA1RE_0LB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1331_01 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD1RF_1LE0LB_0LA1LE_1RG1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0RD1LF_1RE0RB_0RA1RE_1LG1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1331_02 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD1RF_1LE0LB_0LA1LE_1RG1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0RD1LF_1RE0RB_0RA1RE_1LG1LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1331_03 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD1RG_1LE0LB_0LA0RF_---1LD_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0RD1LG_1RE0RB_0RA0LF_---1RD_1LE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_1331_04 : ~halts (TM_from_str "1RB0LB_0RC0RA_0RD---_1LE1LG_1LF1LA_1LG0LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0LD---_1RE1RG_1RF1RA_1RG0RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1331_05 : ~halts (TM_from_str "1RB0LB_0RC0RA_0RD---_1LE1RB_1LF1LA_1LG0LE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0LD---_1RE1LB_1RF1RA_1RG0RE_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1331_06 : ~halts (TM_from_str "1RB0LB_0RC0RA_0RD---_1LE1RB_1LF1LA_1LG0LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0LD---_1RE1LB_1RF1RA_1RG0RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1331_07 : ~halts (TM_from_str "1RB0LB_0RC0RA_0RD---_1LE1RB_1LF1LA_1LG0LE_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0LD---_1RE1LB_1RF1RA_1RG0RE_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_1331_08 : ~halts (TM_from_str "1RB0LB_0RC0RA_0RD1LD_1LE1LG_1LF1LA_1LC0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0LD1RD_1RE1RG_1RF1RA_1RC0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1331_09 : ~halts (TM_from_str "1RB0LB_0RC0RA_0RD1LD_1LE1RB_1LF1LG_1LC0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0LD1RD_1RE1LB_1RF1RG_1RC0RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1331_10 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD---_0LE0RF_1LF0LE_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1331_11 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD0RG_0LE0LD_1LF1RE_1RC0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_1331_12 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD0RG_1LA0LE_1LC1LF_0LD---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_1331_13 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD0RG_1LA0LE_1LC1LF_0LD---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_1331_14 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD0RG_1LA0LE_1LC1LF_0LD---_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
