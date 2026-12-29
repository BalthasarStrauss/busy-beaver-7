(* SBC7_1646.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1646) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1646_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_0RA1RF_1RD1LE_1LB0RD_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF0RC_1LA0RE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF0LC_1RA0LE_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF0RC_1LA0RG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF0LC_1RA0LG_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=101 d1a=1 *)
Lemma sbc7_1646_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF0RC_1LA0RG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF0LC_1RA0LG_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF0RC_1LA1LA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF0LC_1RA1RA_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF0RC_1LA1LG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF0LC_1RA1RG_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF0RC_1RE1LA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF0LC_1LE1RA_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF1LB_1LA0RE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF1RB_1RA0LE_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF1LB_1LA0RG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF1RB_1RA0LG_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF1LB_1LA0RG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF1RB_1RA0LG_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF1LB_1LA1LA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF1RB_1RA1RA_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF1LB_1LA1LG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF1RB_1RA1RG_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1646_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_0LF1LB_1RE1LA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1RD_1RB---_0RF1RB_1LE1RA_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1646_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF0LD_0RE---_0RA0LC_1LG1LB_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RF0RD_0LE---_0LA0RC_1RG1RB_1LE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1646_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF0LD_0RE---_0RA0RB_1RE1LB_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RF0RD_0LE---_0LA0LB_1LE1RB_0RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
