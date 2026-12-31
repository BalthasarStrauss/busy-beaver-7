(* SBC7_10295.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10295) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10295_00 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10295_01 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10295_02 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10295_03 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RD_1LE1RB_0LF---_0LA0LE_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LD_1RE1LB_0RF---_0RA0RE_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10295_04 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RD_1LE1RB_0LF---_0LA0LE_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LD_1RE1LB_0RF---_0RA0RE_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10295_05 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RD_1LE1RB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LD_1RE1LB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10295_06 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RG_1LE---_1LF0LE_0LA1RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LG_1RE---_1RF0RE_0RA1LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10295_07 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RG_1LE1LA_0LF---_0LA0LE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LG_1RE1RA_0RF---_0RA0RE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10295_08 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RG_1LE1LA_0LF---_0LA0LE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LG_1RE1RA_0RF---_0RA0RE_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10295_09 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RG_1LE1RB_0LF---_0LA0LE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LG_1RE1LB_0RF---_0RA0RE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10295_10 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RG_1LE1RB_0LF---_0LA0LE_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LG_1RE1LB_0RF---_0RA0RE_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10295_11 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RG_1LE1RB_0LF---_0LA0LE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LG_1RE1LB_0RF---_0RA0RE_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10295_12 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD1RA_1LE1RB_0LF---_0LA0LE_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD1LA_1RE1LB_0RF---_0RA0RE_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10295_13 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD1RA_1LE1RB_0LF---_0LA0LE_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD1LA_1RE1LB_0RF---_0RA0RE_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10295_14 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD1RA_1LE1RB_0LF---_0LA0LE_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD1LA_1RE1LB_0RF---_0RA0RE_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
