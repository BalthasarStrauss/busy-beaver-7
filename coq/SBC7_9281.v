(* SBC7_9281.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9281) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9281_00 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_0LB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9281_01 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9281_02 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_0LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9281_03 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_0LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9281_04 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9281_05 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9281_06 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9281_07 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1LG0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1RG0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9281_08 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RB_0LF---_1RG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LB_0RF---_1LG0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9281_09 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RD_0LF---_1RG0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LD_0RF---_1LG0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9281_10 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RD_0LF0LG_0RC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LD_0RF0RG_0LC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9281_11 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RD_0LF0RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LD_0RF0LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_9281_12 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RF_0LB0LB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LF_0RB0RB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_9281_13 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RF_0LB0RA_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LF_0RB0LA_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_9281_14 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA0RF_0LB0RB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA0LF_0RB0LB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
