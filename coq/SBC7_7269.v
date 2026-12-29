(* SBC7_7269.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7269) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7269_00 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RF_0LE---_1RB1LF_0LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LF_0RE---_1LB1RF_0RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7269_01 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RF_0LE---_1RG1LF_0LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LF_0RE---_1LG1RF_0RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_02 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RF_0LE1RG_0RF1LC_0LA1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LF_0RE1LG_0LF1RC_0RA1LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_03 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RF_0LE1RG_1RB1LC_0LA1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LF_0RE1LG_1LB1RC_0RA1LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_04 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_05 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_06 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB0RA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB0LA_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_07 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB1LD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB1RD_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_08 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_0RG1LF_0LB1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_0LG1RF_0RB1RG_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_09 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_10 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_11 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_12 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_13 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7269_14 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
