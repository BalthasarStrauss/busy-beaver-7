(* SBC7_14267.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14267) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14267_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LB1RG_0RA0LA_0RE0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14267_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LB1RG_0RA0LA_0RG0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF0LG_0LC0RA_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF0RG_0RC0LA_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF0LG_0LC0RA_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF0RG_0RC0LA_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LA_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RA_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14267_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LA_0LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RA_0RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14267_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LA_0LC0RA_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RA_0RC0LA_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LA_0LC0RA_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RA_0RC0LA_0RG1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LA_0LC0RA_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RA_0RC0LA_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LA_0LC0RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RA_0RC0LF_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LA_0LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RA_0RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14267_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
