(* SBC7_796.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 796) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_796_00 : ~halts (TM_from_str "1RB---_1LC1LB_1LD1LD_1RE0LG_0RG1RF_0RD0RE_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_796_01 : ~halts (TM_from_str "1RB---_1LC1LB_1LD1LD_1RE0LG_1RG1RF_0RD0RE_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_796_02 : ~halts (TM_from_str "1RB---_1LC1LB_1LE1RD_0RC0LE_0LF0RF_1RD1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1RE1LD_0LC0RE_0RF0LF_1LD1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_796_03 : ~halts (TM_from_str "1RB---_1LC1LB_1LF0RD_1LG1RE_0RB0RD_1RC0LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1RF0LD_1RG1LE_0LB0LD_1LC0RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_796_04 : ~halts (TM_from_str "1RB---_1LC1LB_1LF0RD_1LG1RE_0RB0RD_1RE0LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1RF0LD_1RG1LE_0LB0LD_1LE0RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_796_05 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0RA1RE_1RC1RF_1RG0RG_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_796_06 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0RA1RE_1RF1RG_1LC0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_796_07 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0RG0RE_1RF0LB_0RD0RF_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_796_08 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LC1RE_1RC1RF_1RG0RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_796_09 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RA0RE_1RF0LF_0RA0RG_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_796_10 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RA0RE_1RF1RB_---0RG_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_796_11 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1LB1LG_1LE0RF_1RD1RE_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_1RB1RG_1RE0LF_1LD1LE_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_796_12 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1LB1LG_1LE0RF_1RD1RE_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_1RB1RG_1RE0LF_1LD1LE_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_796_13 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1LB1LG_1LE0RF_1RD1RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_1RB1RG_1RE0LF_1LD1LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_796_14 : ~halts (TM_from_str "1RB---_1LC1LB_1RG0LD_1RE0LB_1RF1RA_0RG0RE_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
