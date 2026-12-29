(* SBC7_4715.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4715) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4715_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RF0LF_0LC0RB_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LF0RF_0RC0LB_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE0RB_1RA0LF_0LC1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE0LB_1LA0RF_0RC1LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE0RB_1RB0LF_0LC1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE0LB_1LB0RF_0RC1LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE---_0LB0LF_1LG0LC_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE---_0RB0RF_1RG0RC_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE---_0LB0LF_1LG0LD_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE---_0RB0RF_1RG0RD_1RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE---_1LF0LG_0LB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE---_1RF0RG_0RB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LC_0LB0LF_1LG---_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RC_0RB0RF_1RG---_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LD_0LB0LF_1LG---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RD_0RB0RF_1RG---_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LD_0LB0LF_1LG---_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RD_0RB0RF_1RG---_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_1LF1LG_0LB0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RF_1RF1RG_0RB0RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_1LF1LG_0LB0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RF_1RF1RG_0RB0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0RF_0LB0LF_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0LF_0RB0RF_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0RG_0LB0LF_1LD---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0LG_0RB0RF_1RD---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4715_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1RC_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1LC_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4715_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1RE_0LB0LF_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1LE_0RB0RF_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
