(* SBC7_2606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2606_00 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE0LF_1RB1LC_0RA---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE0RF_1LB1RC_0LA---_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2606_01 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE0LF_1RB1LC_0RE---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE0RF_1LB1RC_0LE---_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2606_02 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE0LF_1RB1LC_0RE---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE0RF_1LB1RC_0LE---_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2606_03 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE0LG_0RF1LC_0LA---_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE0RG_0LF1RC_0RA---_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2606_04 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE0RB_1RB1LF_1LA---_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE0LB_1LB1RF_1RA---_0LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2606_05 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE0RB_1RG1LF_1LA---_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE0LB_1LG1RF_1RA---_0LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2606_06 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE1RB_1RB1LF_1LA0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE1LB_1LB1RF_1RA0RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2606_07 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE1RB_1RB1LF_1LA1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE1LB_1LB1RF_1RA1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2606_08 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE1RF_1RB1LC_0LB0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2606_09 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE1RF_1RB1LC_0LB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2606_10 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RF_0LE1LB_1RA1LF_0LA1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LF_0RE1RB_1LA1RF_0RA1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2606_11 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RF_0LE1LB_1RE1LF_0LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LF_0RE1RB_1LE1RF_0RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2606_12 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RF_0LE1LB_1RE1LF_0LA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LF_0RE1RB_1LE1RF_0RA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2606_13 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RF_0LE1LB_1RE1LF_0LA0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LF_0RE1RB_1LE1RF_0RA0LF_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2606_14 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RF_0LE1LB_1RE1LF_0LA0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LF_0RE1RB_1LE1RF_0RA0LF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
