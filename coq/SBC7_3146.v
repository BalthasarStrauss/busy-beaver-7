(* SBC7_3146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3146_00 : ~halts (TM_from_str "1RB0LE_0LC1LC_1RD1LB_0RE0LA_1RA1RF_0RG---_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_3146_01 : ~halts (TM_from_str "1RB0LE_0LC1LC_1RE1LD_0RB1LF_0RF0RC_0LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_1LE1RD_0LB1RF_0LF0LC_0RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3146_02 : ~halts (TM_from_str "1RB0LE_0LC1LD_---0RD_1LE1RA_1LF0RF_1RC1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_---0LD_1RE1LA_1RF0LF_1LC1RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3146_03 : ~halts (TM_from_str "1RB0LE_0LC1LD_---0RD_1LE1RA_1LF0RF_1RC1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_---0LD_1RE1LA_1RF0LF_1LC1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3146_04 : ~halts (TM_from_str "1RB0LE_0LC1LD_---0RD_1LE1RA_1LF0RF_1RC1LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_---0LD_1RE1LA_1RF0LF_1LC1RG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3146_05 : ~halts (TM_from_str "1RB0LE_0LC1LD_---0RD_1LE1RA_1LF0RF_1RC1LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_---0LD_1RE1LA_1RF0LF_1LC1RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3146_06 : ~halts (TM_from_str "1RB0LE_0LC1LD_0LA0RD_1LE1RG_0LF---_1RG1LC_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_0RA0LD_1RE1LG_0RF---_1LG1RC_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3146_07 : ~halts (TM_from_str "1RB0LE_0LC1LD_0LA1RD_0RE0RD_0RF0LC_1LB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3146_08 : ~halts (TM_from_str "1RB0LE_0LC1LD_0RF0RD_1LE1RC_1LB1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_0LF0LD_1RE1LC_1RB1RF_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3146_09 : ~halts (TM_from_str "1RB0LE_0LC1LD_0RF0RD_1LE1RC_1LB1LF_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_0LF0LD_1RE1LC_1RB1RF_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3146_10 : ~halts (TM_from_str "1RB0LE_0LC1LD_0RF0RD_1LE1RC_1LB1LF_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_0LF0LD_1RE1LC_1RB1RF_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3146_11 : ~halts (TM_from_str "1RB0LE_0LC1LD_0RF0RD_1LE1RC_1LB1LF_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_0LF0LD_1RE1LC_1RB1RF_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3146_12 : ~halts (TM_from_str "1RB0LE_0LC1LD_0RF0RD_1LE1RC_1LB1LF_1LA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_0LF0LD_1RE1LC_1RB1RF_1RA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3146_13 : ~halts (TM_from_str "1RB0LE_0LC1LD_1LA0RD_1RC1LB_1LF---_0RB0LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_1RA0LD_1LC1RB_1RF---_0LB0RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3146_14 : ~halts (TM_from_str "1RB0LE_0LC1LD_1LA0RD_1RC1LB_1LF---_0RB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_1RA0LD_1LC1RB_1RF---_0LB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
