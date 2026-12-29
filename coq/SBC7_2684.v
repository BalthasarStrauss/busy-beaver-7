(* SBC7_2684.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2684) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2684_00 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD1RB_0LE0RG_1LA1LF_0LA---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD1LB_0RE0LG_1RA1RF_0RA---_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2684_01 : ~halts (TM_from_str "1RB0LD_0RC1RD_0LD1RF_1RE0LB_1LF---_1RG0LA_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2684_02 : ~halts (TM_from_str "1RB0LD_0RC1RD_0LD1RG_0RE0LD_1LF---_0LA0RB_0RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_03 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE0LG_0LA1LE_0RE0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE0RG_0RA1RE_0LE0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_04 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE0LG_0LA1LE_0RE0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE0RG_0RA1RE_0LE0RF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_05 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LF_0LA1LE_0RE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RF_0RA1RE_0LE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_06 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LF_0LA1LE_0RE0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RF_0RA1RE_0LE0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_07 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_0RE0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_0LE0RA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_08 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_0RE0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_0LE0RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_09 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_0RE0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_0LE0RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_10 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_0RE0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_0LE0RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_11 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_0RE0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_0LE0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_12 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_0RE0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_0LE0RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_13 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_0RE0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_0LE0RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2684_14 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_0RE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_0LE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.
