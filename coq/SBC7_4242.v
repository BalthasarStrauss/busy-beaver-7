(* SBC7_4242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4242_00 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC0LB_1LD0LE_0RF0RA_1LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC0RB_1RD0RE_0LF0LA_1RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4242_01 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_---0LE_0RF0RA_1LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_---0RE_0LF0LA_1RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_4242_02 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_0RF0RA_1LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_0LF0LA_1RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4242_03 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4242_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4242_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4242_06 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4242_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1LA0LE_0RF0RA_1LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1RA0RE_0LF0LA_1RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_4242_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1LB0LE_0RF0RA_1LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1RB0RE_0LF0LA_1RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4242_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1LB0LE_1LA0RA_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1RB0RE_1RA0LA_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4242_10 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1LB0LE_1LA0RA_1LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1RB0RE_1RA0LA_1RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4242_11 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1LB0LE_1LA0RA_1LE1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1RB0RE_1RA0LA_1RE1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4242_12 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1LB0LE_1LA0RA_1LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1RB0RE_1RA0LA_1RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4242_13 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1LB0LE_1LA0RA_1LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1RB0RE_1RA0LA_1RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4242_14 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1RC0LE_1LA0RA_1LE1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1LC0RE_1RA0LA_1RE1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.
