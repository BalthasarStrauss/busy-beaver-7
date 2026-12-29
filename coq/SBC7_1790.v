(* SBC7_1790.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1790) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1790_00 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0RF_1LA0LB_---1LF_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0LF_1RA0RB_---1RF_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1790_01 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0RG_0RE0LB_---1LF_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0LG_0LE0RB_---1RF_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1790_02 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0RG_1LA0LB_---1LF_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0LG_1RA0RB_---1RF_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1790_03 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LA_0RC0RE_1RF1LF_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1790_04 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LC_1RB0LC_1RF1RG_0RA0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1790_05 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LC_1RB0LC_1RF1RG_0RD0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1790_06 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LC_1RB1RA_1RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1790_07 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LD_0RE0LB_---1LF_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RD_0LE0RB_---1RF_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1790_08 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LE_0RC0LB_1LA1LF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RE_0LC0RB_1RA1RF_---1LG_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1790_09 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LE_1LA0LB_1LA1LF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RE_1RA0RB_1RA1RF_---1LG_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1790_10 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA0LB_---1RF_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA0RB_---1LF_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1790_11 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA0LB_---1RF_1RG0RF_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA0RB_---1LF_1LG0LF_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1790_12 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA0LB_0RF0LB_1RD0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA0RB_0LF0RB_1LD0LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1790_13 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA0LB_0RF0RF_1RD0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA0RB_0LF0LF_1LD0LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1790_14 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA0LB_0RF1LD_1RD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA0RB_0LF1RD_1LD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
