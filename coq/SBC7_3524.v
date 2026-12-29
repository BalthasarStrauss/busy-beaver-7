(* SBC7_3524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3524_00 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LA0RD_1RC0RA_1LF1LG_0LA0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1RA0LD_1LC0LA_1RF1RG_0RA0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3524_01 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LA0RD_1RC0RA_1LF1LG_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1RA0LD_1LC0LA_1RF1RG_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3524_02 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LA0RD_1RC0RA_1LF1LG_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1RA0LD_1LC0LA_1RF1RG_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3524_03 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD0RB_1LA1LB_1LC0LF_1LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD0LB_1RA1RB_1RC0RF_1RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3524_04 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RG1LD_1LE0RE_0LC0LF_0RC---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1LG1RD_1RE0LE_0RC0RF_0LC---_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3524_05 : ~halts (TM_from_str "1RB0LE_1LC---_0LA1LD_1LE0RE_0LF1LG_1RG1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0RA1RD_1RE0LE_0RF1RG_1LG1RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3524_06 : ~halts (TM_from_str "1RB0LE_1LC---_0LB0LD_1RE1LD_1RF1RG_1RA0RE_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3524_07 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE1RA_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3524_08 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RE1RG_1RF0RF_0LA1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3524_09 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RE1RG_1RF0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3524_10 : ~halts (TM_from_str "1RB0LE_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3524_11 : ~halts (TM_from_str "1RB0LE_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3524_12 : ~halts (TM_from_str "1RB0LE_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3524_13 : ~halts (TM_from_str "1RB0LE_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3524_14 : ~halts (TM_from_str "1RB0LE_1LC---_0LE0RD_0RF0LB_1RF1RB_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
