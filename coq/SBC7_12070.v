(* SBC7_12070.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12070) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12070_00 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE---_1RF0LB_1LF0RA_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE---_1LF0RB_1RF0LA_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12070_01 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE---_1RF0LC_1LF0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE---_1LF0RC_1RF0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12070_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE---_1RF0LC_1LF0RA_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE---_1LF0RC_1RF0LA_0LG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12070_03 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE---_1RF0LC_1LF0RA_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE---_1LF0RC_1RF0LA_1RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12070_04 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE0LF_1RF0LB_0RD0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE0RF_1LF0RB_0LD0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12070_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE0RA_1RD0LB_1RD0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE0LA_1LD0RB_1LD0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12070_06 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE0RA_1RD0LB_1RF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE0LA_1LD0RB_1LF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12070_07 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE0RA_1RF0LB_1RD0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE0LA_1LF0RB_1LD0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12070_08 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE0RA_1RF0LB_1RF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE0LA_1LF0RB_1LF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12070_09 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE1LF_0RD0LB_1RF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE1RF_0LD0RB_1LF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12070_10 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE1LF_1RF0LB_1RF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE1RF_1LF0RB_1LF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12070_11 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE1LG_0LF0LB_1RF0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE1RG_0RF0RB_1LF0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12070_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RC1LD_1LE1LG_0LF0LB_1RF0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LC1RD_1RE1RG_0RF0RB_1LF0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12070_13 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD0LD_0RE1RA_0LB---_0RC0RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12070_14 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0LG_---0RA_0LG1RD_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0RG_---0LA_0RG1LD_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
