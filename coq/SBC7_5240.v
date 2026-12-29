(* SBC7_5240.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5240) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5240_00 : ~halts (TM_from_str "1RB0RC_1LC---_0LE0RD_0RG0LB_1RF1RB_0RG1LA_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5240_01 : ~halts (TM_from_str "1RB0RC_1LC---_0LF0RD_0RE0LD_1LC1RG_1RD0LD_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5240_02 : ~halts (TM_from_str "1RB0RC_1LC---_0LG0RD_0RE1LD_1RG1RF_1RD1LG_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5240_03 : ~halts (TM_from_str "1RB0RC_1LC---_0LG1LD_0RE1LA_0LF1RD_0RB0LC_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0RG1RD_0LE1RA_0RF1LD_0LB0RC_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5240_04 : ~halts (TM_from_str "1RB0RC_1LC---_0LG1RD_0RA0RE_0LF0RC_0RB0LC_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0RG1LD_0LA0LE_0RF0LC_0LB0RC_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5240_05 : ~halts (TM_from_str "1RB0RC_1LC---_0RD0RA_1LE1RF_0LF0RA_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5240_06 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_0LF0LE_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_0RF0RE_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5240_07 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_0LF0LF_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_0RF0RF_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5240_08 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_0LF0LF_0LG0LD_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_0RF0RF_0RG0RD_1LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5240_09 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_0LF0RC_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_0RF0LC_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5240_10 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_0LF0RC_0LG0LD_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_0RF0LC_0RG0RD_1LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5240_11 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_0LF0RD_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_0RF0LD_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5240_12 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_0LF0RD_0LG0LD_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_0RF0LD_0RG0RD_1LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5240_13 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_0LF1RG_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_0RF1LG_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5240_14 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1LD1LE_0LF1RG_0LG0LD_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1RD1RE_0RF1LG_0RG0RD_1LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
