(* SBC7_11100.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11100) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11100_00 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LA0LD_1LE0RE_1RA0LF_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RA0RD_1RE0LE_1LA0RF_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11100_01 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LA0LD_1LE0RE_1RA0LF_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RA0RD_1RE0LE_1LA0RF_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11100_02 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LA0LD_1LE0RE_1RA0LF_1LD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RA0RD_1RE0LE_1LA0RF_1RD1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11100_03 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LA0LD_1LE0RE_1RA0LF_1LD1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RA0RD_1RE0LE_1LA0RF_1RD1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11100_04 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LA0LD_1LE0RE_1RA0LF_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RA0RD_1RE0LE_1LA0RF_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11100_05 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0LD_0RE0RG_1LD1LF_1LG---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0RD_0LE0LG_1RD1RF_1RG---_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11100_06 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0LF_1LE---_1RA0LG_0RC0RE_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0RF_1RE---_1LA0RG_0LC0LE_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11100_07 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0LF_1LE---_1RA0LG_0RG0RE_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0RF_1RE---_1LA0RG_0LG0LE_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11100_08 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0LF_1LE1LG_1RA0LC_0RC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0RF_1RE1RG_1LA0RC_0LC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_11100_09 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1LE0LF_1RC1LG_0RC---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1RE0RF_1LC1RG_0LC---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_11100_10 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1LE1LD_1RC1LF_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1RE1RD_1LC1RF_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_11100_11 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1LE1LD_1RC1LF_0LD0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1RE1RD_1LC1RF_0RD0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_11100_12 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1LE1LF_1RC1LG_1LE---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1RE1RF_1LC1RG_1RE---_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_11100_13 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1LE1LF_1RC1LG_1LE---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1RE1RF_1LC1RG_1RE---_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11100_14 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1RC1LE_0LF0LC_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1LC1RE_0RF0RC_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
