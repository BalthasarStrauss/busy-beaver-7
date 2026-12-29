(* SBC7_3148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3148_00 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RF1LD_1LE0RE_0LC1RG_0RD---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RF_1LF1RD_1RE0LE_0RC1LG_0LD---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3148_01 : ~halts (TM_from_str "1RB0LE_0LC1LG_---0RD_1LE1RA_1LF0RF_1RC1LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_---0LD_1RE1LA_1RF0LF_1LC1RG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3148_02 : ~halts (TM_from_str "1RB0LE_0LC1LG_0RD0LB_1LE0RE_0LF1RC_1RC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3148_03 : ~halts (TM_from_str "1RB0LE_0LC1LG_0RD1LB_1RA1RG_1RC1LF_0LE0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3148_04 : ~halts (TM_from_str "1RB0LE_0LC1LG_0RG0RD_1LE---_0LF0RF_1RC1LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_0LG0LD_1RE---_0RF0LF_1LC1RG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3148_05 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LA0RD_1RC1LB_1LF---_1LB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1RA0LD_1LC1RB_1RF---_1RB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3148_06 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LA0RD_1RC1LB_1LF---_1LD0LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1RA0LD_1LC1RB_1RF---_1RD0RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3148_07 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LA0RD_1RC1LB_1LF---_1RB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1RA0LD_1LC1RB_1RF---_1LB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3148_08 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LA0RD_1RC1LB_1LF---_1RC0LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1RA0LD_1LC1RB_1RF---_1LC0RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3148_09 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RE_1RC1LB_1LA0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LE_1LC1RB_1RA0RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3148_10 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RE_1RC1LB_1LA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LE_1LC1RB_1RA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3148_11 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RE_1RC1LB_1LA0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LE_1LC1RB_1RA0RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3148_12 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RE_1RC1LB_1LA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LE_1LC1RB_1RA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3148_13 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE0RG_1RC1LB_1LA0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE0LG_1LC1RB_1RA0RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3148_14 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0RD_0LE---_1LB1RC_0RE0RF_0RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
