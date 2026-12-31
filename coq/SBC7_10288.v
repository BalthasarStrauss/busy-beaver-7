(* SBC7_10288.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10288) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_00 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_01 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_02 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_03 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_04 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_05 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_06 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_07 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_08 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_09 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_10 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10288_11 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10288_12 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LD_1LE0RF_0LF0RB_0LA0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RD_1RE0LF_0RF0LB_0RA0RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10288_13 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LD_1LE0RF_0LF0RB_0LA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RD_1RE0LF_0RF0LB_0RA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10288_14 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LD_1LE0RF_0LF0RB_0LA1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RD_1RE0LF_0RF0LB_0RA1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
