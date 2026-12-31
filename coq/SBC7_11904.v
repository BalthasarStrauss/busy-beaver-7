(* SBC7_11904.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11904) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11904_00 : ~halts (TM_from_str "1RB1RF_0LC1LA_---1RD_1LE0LG_1RA0LD_0RB0RE_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11904_01 : ~halts (TM_from_str "1RB1RF_0LC1LA_1LD1RC_---0LE_0LF1LF_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_11904_02 : ~halts (TM_from_str "1RB1RF_0LC1LA_1RB0RD_0RE---_1LF1RC_0LG1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RA_1LB0LD_0LE---_1RF1LC_0RG1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_11904_03 : ~halts (TM_from_str "1RB1RF_0LC1LB_0LE1LD_0LB0LF_1RA0RA_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_0RE1RD_0RB0RF_1LA0LA_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_11904_04 : ~halts (TM_from_str "1RB1RF_0LC1LB_0LE1LD_0LB1LE_1RA0RA_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_0RE1RD_0RB1RE_1LA0LA_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_11904_05 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LE0LD_1RC0RC_0LF0LB_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1RE0RD_1LC0LC_0RF0RB_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_11904_06 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LE1LD_0LB0LF_0LF0LB_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1RE1RD_0RB0RF_0RF0RB_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_11904_07 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LE1LD_0LB0LF_0LF0RC_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1RE1RD_0RB0RF_0RF0LC_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_11904_08 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LE1LD_0LB0LF_1RC0LB_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1RE1RD_0RB0RF_1LC0RB_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_11904_09 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LE1LD_0LB0LF_1RC0RC_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1RE1RD_0RB0RF_1LC0LC_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_11904_10 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LE1LD_0LB0RF_0LF0RC_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1RE1RD_0RB0LF_0RF0LC_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_11904_11 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD0LD_0RE0RG_0LF1RA_1LB0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LD0RD_0LE0LG_0RF1LA_1RB0RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11904_12 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_0RE1LG_---1RF_0RG0LB_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11904_13 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_0RE1LG_---1RF_0RG0LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11904_14 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_0RE1RF_---1LC_0RA0RG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
