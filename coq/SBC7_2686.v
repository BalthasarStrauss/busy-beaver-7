(* SBC7_2686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2686_00 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1LB_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1RB_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2686_01 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_0RG1LF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_0LG1RF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2686_02 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2686_03 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RG_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LG_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2686_04 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RG_1RB1LF_1LD0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LG_1LB1RF_1RD0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2686_05 : ~halts (TM_from_str "1RB0LD_0RC1RD_1RD---_0LE0LB_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_2686_06 : ~halts (TM_from_str "1RB0LD_0RC1RD_1RD1RG_0RE0LG_1LF1RA_0LA---_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2686_07 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LC0LD_1LA1LD_1RF1RG_0RA0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2686_08 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA0RF_0RA1RF_1LG1RB_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2686_09 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1LD_1LD1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2686_10 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1LD_1RA1RF_1RG0RG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2686_11 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1LD_1RA1RF_1RG0RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2686_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1LD_1RA1RF_1RG0RG_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2686_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1LD_1RA1RF_1RG0RG_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2686_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1LD_1RA1RF_1RG0RG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
