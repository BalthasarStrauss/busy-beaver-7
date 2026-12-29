(* SBC7_261.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 261) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_00 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_01 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_02 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_03 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_04 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_05 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_06 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_07 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_08 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_09 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_10 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_261_11 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LG0RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RG0LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_261_12 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LG0RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RG0LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_261_13 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LG_1LB0RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RG_1RB0LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_261_14 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LG_1LG0RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RG_1RG0LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
