(* SBC7_6949.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6949) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6949_00 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LE1LD_1LE---_1RB0LB_0RA1RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LF_1RE1RD_1RE---_1LB0RB_0LA1LG_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6949_01 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LE1LD_1LE---_1RB0LB_0RA1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LF_1RE1RD_1RE---_1LB0RB_0LA1LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6949_02 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LA1RD_1RE---_1RF0RD_1RC0RB_1LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6949_03 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LA1RD_1RE---_1RF0RD_1RG0RB_1LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6949_04 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF0RD_1LE---_0LC0LC_1LG0RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF0LD_1RE---_0RC0RC_1RG0LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6949_05 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF0RD_1LE---_0LC0LC_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF0LD_1RE---_0RC0RC_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6949_06 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF0RD_1LE---_0LC0LC_1LG1LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF0LD_1RE---_0RC0RC_1RG1RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6949_07 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF0RD_1LE---_0LC0LC_1LG1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF0LD_1RE---_0RC0RC_1RG1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6949_08 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF0RD_1LE---_0LC0LC_1RC1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF0LD_1RE---_0RC0RC_1LC1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6949_09 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF1RD_1LE---_0LC0LC_1LG0RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF1LD_1RE---_0RC0RC_1RG0LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6949_10 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF1RD_1LE---_0LC0LC_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF1LD_1RE---_0RC0RC_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6949_11 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF1RD_1LE---_0LC0LC_1LG1LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF1LD_1RE---_0RC0RC_1RG1RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6949_12 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF1RD_1LE---_0LC0LC_1LG1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF1LD_1RE---_0RC0RC_1RG1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6949_13 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF1RD_1LE---_0LC0LC_1RC1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF1LD_1RE---_0RC0RC_1LC1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_6949_14 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF1RD_1LE---_1RE0LC_1LG0RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF1LD_1RE---_1LE0RC_1RG0LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
