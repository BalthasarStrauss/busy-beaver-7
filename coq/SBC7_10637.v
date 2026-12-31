(* SBC7_10637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_00 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RF_0LE1RG_1RF1LC_0LA0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LF_0RE1LG_1LF1RC_0RA0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_01 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RF_0LE1RG_1RF1LC_0LA1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LF_0RE1LG_1LF1RC_0RA1RB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_02 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RF_0LE1RG_1RF1LC_0LA1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LF_0RE1LG_1LF1RC_0RA1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_03 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RF_0LE1RG_1RF1LC_0LA1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LF_0RE1LG_1LF1RC_0RA1LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_04 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_05 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LA_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_06 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_07 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_08 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LA_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_09 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RC_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LC_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_10 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB1LD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB1RD_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_11 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB1RG_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_12 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_13 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10637_14 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
