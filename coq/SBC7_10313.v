(* SBC7_10313.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10313) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10313_00 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1LC_1LE1RB_0LF---_0LA0LE_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1RC_1RE1LB_0RF---_0RA0RE_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10313_01 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1LC_1LE1RB_0LF---_0LA0LE_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1RC_1RE1LB_0RF---_0RA0RE_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10313_02 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1LC_1LE1RB_0LF---_0LA0LE_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1RC_1RE1LB_0RF---_0RA0RE_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10313_03 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1LC_1LE1RB_0LF---_0LA0LE_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1RC_1RE1LB_0RF---_0RA0RE_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10313_04 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1LC_1LE1RB_0LF---_0LA0LE_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1RC_1RE1LB_0RF---_0RA0RE_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10313_05 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RA_1LE1RB_0LF---_0LA0LE_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LA_1RE1LB_0RF---_0RA0RE_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10313_06 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RA_1LE1RB_0LF---_0LA0LE_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LA_1RE1LB_0RF---_0RA0RE_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10313_07 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RA_1LE1RB_0LF---_0LA0LE_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LA_1RE1LB_0RF---_0RA0RE_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10313_08 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RA_1LE1RB_0LF---_0LA0LE_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LA_1RE1LB_0RF---_0RA0RE_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10313_09 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RB_1LE1LA_0LF---_0LA0LE_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LB_1RE1RA_0RF---_0RA0RE_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10313_10 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RB_1LE1LB_0LF---_0LA0LE_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LB_1RE1RB_0RF---_0RA0RE_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10313_11 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RB_1LE1LB_0LF---_0LA0LE_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LB_1RE1RB_0RF---_0RA0RE_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10313_12 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RB_1LE1LB_0LF---_0LA0LE_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LB_1RE1RB_0RF---_0RA0RE_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10313_13 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RB_1LE1RB_0LF---_0LA0LE_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LB_1RE1LB_0RF---_0RA0RE_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10313_14 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RB_1LE1RB_0LF---_0LA0LE_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LB_1RE1LB_0RF---_0RA0RE_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.
