(* SBC7_10003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10003) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LD_0RC1RB_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RD_0LC1LB_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LD_0RC1RB_0LC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RD_0LC1LB_0RC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LD_0RC1RB_0LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RD_0LC1LB_0RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LE_0RC1RB_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RE_0LC1LB_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LE_0RC1RB_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RE_0LC1LB_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LE_0RC1RB_0LC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RE_0LC1LB_0RC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LE_0RC1RB_0LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RE_0LC1LB_0RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LE_0RC1RB_0LC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RE_0LC1LB_0RC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10003_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LG_0RC1RB_0LC0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RG_0LC1LB_0RC0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LG_0RC1RB_0LC0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RG_0LC1LB_0RC0LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LG_0RC1RB_0LC0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RG_0LC1LB_0RC0LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LG_0RC1RB_0LC0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RG_0LC1LB_0RC0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LG_0RC1RB_0LC0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RG_0LC1LB_0RC0LD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10003_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LG_0RC1RB_0LC1LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RG_0LC1LB_0RC1RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10003_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LG_0RC1RB_0LC1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RG_0LC1LB_0RC1RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
