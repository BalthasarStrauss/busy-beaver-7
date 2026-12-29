(* SBC7_5583.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5583) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5583_00 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RE---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LE---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5583_01 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RG---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LG---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5583_02 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RB---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LB---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5583_03 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_1LF0RE_0RB---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_1RF0LE_0LB---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5583_04 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_1LE0LG_0LF0RB_1RB---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_1RE0RG_0RF0LB_1LB---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5583_05 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_1LE0LG_0LF0RB_1RD---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_1RE0RG_0RF0LB_1LD---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5583_06 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_1LE0LG_1LF0RB_0RB---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_0LB---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5583_07 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_0LE0LG_0RA1LF_0RD1LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5583_08 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_0LE0LG_0RA1LF_1LB1LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5583_09 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_0LE0LG_0RA1LF_1RF1LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5583_10 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1LF_1LE---_0RB1LF_0LA0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1RF_1RE---_0LB1RF_0RA0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5583_11 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_0LE1RG_1LB0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_5583_12 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_5583_13 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_5583_14 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
