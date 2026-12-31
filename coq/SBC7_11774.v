(* SBC7_11774.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11774) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11774_00 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RA0LB_1LG0LF_---0RD_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LA0RB_1RG0RF_---0LD_0LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11774_01 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RA0LB_1LG0LF_---0RD_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LA0RB_1RG0RF_---0LD_0LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11774_02 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RA0LB_1LG0LF_---0RD_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LA0RB_1RG0RF_---0LD_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11774_03 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RA0LB_1LG0LF_---0RD_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LA0RB_1RG0RF_---0LD_1LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11774_04 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RA0LB_1LG0LF_---0RG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LA0RB_1RG0RF_---0LG_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11774_05 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RA0LB_1LG0LF_---0RG_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LA0RB_1RG0RF_---0LG_1LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11774_06 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RA0LE_1LC0LF_1LG0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LA0RE_1RC0RF_1RG0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11774_07 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RA0LE_1LC0LF_1LG0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LA0RE_1RC0RF_1RG0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_11774_08 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RE0LB_0RF0LA_---1RG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LE0RB_0LF0RA_---1LG_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11774_09 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RE1LE_0LF0RA_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LE1RE_0RF0LA_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11774_10 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RE1LE_0LF0RA_1LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LE1RE_0RF0LA_1RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11774_11 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RE1LF_---0RA_0LG0LC_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LE1RF_---0LA_0RG0RC_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11774_12 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RE1LF_---0RA_0LG0LC_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LE1RF_---0LA_0RG0RC_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11774_13 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RE1LF_---0RA_0LG0RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LE1RF_---0LA_0RG0LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11774_14 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RE1LF_---0RA_0LG1RB_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LE1RF_---0LA_0RG1LB_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
