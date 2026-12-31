(* SBC7_10638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_00 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_01 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_02 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB1LB_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB1RB_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_03 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB1LD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB1RD_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_04 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB1RG_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_05 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB0RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB0LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_06 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB0RA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB0LA_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_07 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB0RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB0LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_08 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB0RA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB0LA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_09 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB0RA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB0LA_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_10 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB0RC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB0LC_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_11 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB0RC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB0LC_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_12 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB0RC_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB0LC_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_13 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10638_14 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
