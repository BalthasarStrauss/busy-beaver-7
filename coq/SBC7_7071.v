(* SBC7_7071.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7071) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_00 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_0LE---_1RF0RD_1LF0LG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_0RE---_1LF0LD_1RF0RG_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_01 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_0LE---_1RF1RF_1LF0LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_0RE---_1LF1LF_1RF0RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_02 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_0LE---_1RF1RF_1LF0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_0RE---_1LF1LF_1RF0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_03 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_0LE---_1RF1RF_1LF0LG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_0RE---_1LF1LF_1RF0RG_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_04 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_0LE1LF_1RF0RD_1LE0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_0RE1RF_1LF0LD_1RE0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_05 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB0LG_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB0RG_0LG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_06 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB0RG_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB0LG_0LG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_07 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB0LG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_08 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB1LG_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB1RG_0LG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_09 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB1LG_0RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB1RG_0LG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_10 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_11 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB1RG_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB1LG_0RG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_12 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB1RG_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB1LG_0LG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_13 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB1LG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7071_14 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB1RG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB1LG_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
