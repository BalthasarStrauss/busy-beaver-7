(* SBC7_3107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3107_00 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LE0RD_1LA1RB_0LF1RG_0RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1RE0LD_1RA1LB_0RF1LG_0LD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3107_01 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LE0RD_1LA1RB_0LF1RG_1RB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1RE0LD_1RA1LB_0RF1LG_1LB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3107_02 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LE1RD_0RC1LB_0LF1RG_1RB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1RE1LD_0LC1RB_0RF1LG_1LB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3107_03 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LE1RD_0RC1LB_0LF1RG_1RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1RE1LD_0LC1RB_0RF1LG_1LD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3107_04 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RA0LD_1RE0LD_1LA1RF_0RG---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3107_05 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RA0LD_1RE1RB_1LA1RF_0RG---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3107_06 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RA1LD_0LE0LB_1LA1RF_0RG---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3107_07 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RD1RC_1LA0RE_1RB1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_3107_08 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RE1LD_1RB1LF_0RF0RC_0LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LE1RD_1LB1RF_0LF0LC_0RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_3107_09 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RE1LD_1RE1LF_0RF0RC_0LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LE1RD_1LE1RF_0LF0LC_0RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_3107_10 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RE1RD_0RE---_1LF0RA_0LG0LA_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3107_11 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RF1LD_1LE1RF_0LC1RG_0RD0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LF1RD_1RE1LF_0RC1LG_0LD0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3107_12 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RF1RD_0LA---_1LA1RE_1RA0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3107_13 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RF1RD_1LA---_1LA1LB_0LE0RG_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3107_14 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RF1RD_1LA---_1LA1LB_0LG0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
