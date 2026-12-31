(* SBC7_9969.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9969) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9969_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RB0LE_0LF0RD_0RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LB0RE_0RF0LD_0LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9969_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RB0LE_0LF0RD_0RB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LB0RE_0RF0LD_0LB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9969_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RB0LE_0LF1LC_0RB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LB0RE_0RF1RC_0LB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9969_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RB0LE_0LF1LF_0RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LB0RE_0RF1RF_0LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9969_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RB0LE_0LF1LF_0RB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LB0RE_0RF1RF_0LB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9969_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RB0LE_0LF1LF_0RB1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LB0RE_0RF1RF_0LB1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9969_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RB0LE_0LF1LG_0RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LB0RE_0RF1RG_0LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9969_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RB0LE_0LF1LG_0RB0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LB0RE_0RF1RG_0LB0RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9969_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RB0LE_0LF1LG_0RB0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LB0RE_0RF1RG_0LB0RC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9969_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LE_0LF0RA_0RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RE_0RF0LA_0LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9969_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LG_0RA1RF_0LG---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RG_0LA1LF_0RG---_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9969_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0RA_0RA1RF_0LG---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0LA_0LA1LF_0RG---_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9969_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LD_1LE1LA_0RA0LG_0RD---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RD_1RE1RA_0LA0RG_0LD---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9969_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LD_1LE1LA_0RA0LG_1RB---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RD_1RE1RA_0LA0RG_1LB---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9969_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LD_1LE1LA_1LA0LG_0RD---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RD_1RE1RA_1RA0RG_0LD---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
