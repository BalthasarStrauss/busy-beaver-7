(* SBC7_12067.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12067) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_00 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE1LF_0RD0LB_1RG0RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE1RF_0LD0RB_1LG0LA_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_01 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE1LF_1RF0LB_0LG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE1RF_1LF0RB_0RG0LA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE1LF_1RF0LB_1LG0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE1RF_1LF0RB_1RG0LA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_03 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE1LF_1RF0LB_1RG0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE1RF_1LF0RB_1LG0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_04 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE1LF_1RF0LB_1RG0RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE1RF_1LF0RB_1LG0LA_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE1LG_1RF0LB_0RD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE1RG_1LF0RB_0LD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_06 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE1LG_1RF0LB_1RF0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE1RG_1LF0RB_1LF0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_07 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE1LG_1RF0LB_1RF0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE1RG_1LF0RB_1LF0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_08 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE1RG_1RF0LB_1RD0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE1LG_1LF0RB_1LD0LA_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_12067_09 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LE1LD_1LA---_1RD0LD_1LF0RG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RE1RD_1RA---_1LD0RD_1RF0LG_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_12067_10 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LE1LD_1LA---_1RD0LD_1LF0RG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RE1RD_1RA---_1LD0RD_1RF0LG_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12067_11 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LE1LD_1LE---_1RF0LG_0RG0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RE1RD_1RE---_1LF0RG_0LG0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LG1LD_1LE---_1RF0LB_1LF0RA_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RG1RD_1RE---_1LF0RB_1RF0LA_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_13 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LG1LD_1LE---_1RF0LB_1LF0RA_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RG1RD_1RE---_1LF0RB_1RF0LA_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12067_14 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LG1LD_1LE---_1RF0LB_1LF0RA_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RG1RD_1RE---_1LF0RB_1RF0LA_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
