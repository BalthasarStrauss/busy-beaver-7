(* SBC7_260.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 260) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_00 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_01 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_02 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_03 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_04 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_05 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_06 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_07 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_08 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_09 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_10 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_260_11 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LB_0RF0LG_1LB0RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RB_0LF0RG_1RB0LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_260_12 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LB_0RF0LG_1LB0RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RB_0LF0RG_1RB0LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_13 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LB_0RF0LG_1LG0RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RB_0LF0RG_1RG0LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_260_14 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LB_0RF0LG_1LG0RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RB_0LF0RG_1RG0LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
