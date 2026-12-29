(* SBC7_4986.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4986) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4986_00 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_0RD1LE_1LA0LF_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_0LD1RE_1RA0RF_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4986_01 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_0RD1LE_1LA0LF_1LD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_0LD1RE_1RA0RF_1RD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4986_02 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_1LD1LF_1LG0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_1RD1RF_1RG0LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4986_03 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LB0LF_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RB0RF_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4986_04 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LB0LF_1LD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RB0RF_1RD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4986_05 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LC0LF_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RC0RF_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4986_06 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LC0LF_1LD0LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RC0RF_1RD0RG_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4986_07 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LC0LF_1LD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RC0RF_1RD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4986_08 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LC0LF_1RE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RC0RF_1LE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4986_09 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LC0LF_1RE0LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RC0RF_1LE0RG_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4986_10 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LC0LF_1RE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RC0RF_1LE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4986_11 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LG0LF_1LD0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RG0RF_1RD0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4986_12 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LG0LF_1LD0LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RG0RF_1RD0RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4986_13 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LG0LF_1LD0LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RG0RF_1RD0RC_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4986_14 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LG0LF_1LD0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RG0RF_1RD0RC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
