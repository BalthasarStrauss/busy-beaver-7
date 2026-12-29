(* SBC7_1749.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1749) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1749_00 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LB_1RF1RG_1LA0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RB_1LF1LG_1RA0LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1749_01 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LE_0RF1LG_0LD1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RE_0LF1RG_0RD1RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1749_02 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LG_1RF0RE_1LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RG_1LF0LE_1RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1749_03 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD1RE_1LA0LB_0LF---_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD1LE_1RA0RB_0RF---_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1749_04 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD1RE_1LA0LB_0LF---_1LA0RG_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD1LE_1RA0RB_0RF---_1RA0LG_1LF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1749_05 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD1RE_1LA0LD_0LE0RF_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD1LE_1RA0RD_0RE0LF_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1749_06 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD1RE_1LA0LF_0LE0RF_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD1LE_1RA0RF_0RE0LF_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1749_07 : ~halts (TM_from_str "1RB0LC_0LA0RC_1RD1LE_0RE0LB_1LF1LG_0LC0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1LD1RE_0LE0RB_1RF1RG_0RC0LD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1749_08 : ~halts (TM_from_str "1RB0LC_0LA0RD_0LD0RG_1RE1LF_0RF0LB_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_0RD0LG_1LE1RF_0LF0RB_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1749_09 : ~halts (TM_from_str "1RB0LC_0LA0RD_0LD1RG_1RE1LF_0RF0LB_1LC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_0RD1LG_1LE1RF_0LF0RB_1RC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1749_10 : ~halts (TM_from_str "1RB0LC_0LA0RD_0LD1RG_1RE1LF_0RF0LB_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_0RD1LG_1LE1RF_0LF0RB_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1749_11 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE0LC_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1749_12 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE0LF_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1749_13 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE0RG_1LA0RF_1RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1749_14 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE0RG_1LC0RF_1RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.
