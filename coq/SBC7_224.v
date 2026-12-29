(* SBC7_224.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 224) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_224_00 : ~halts (TM_from_str "1RB---_0LB1RC_0LD0RG_1RF1LE_0LC0RF_0RA0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0RD0LG_1LF1RE_0RC0LF_0LA0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_224_01 : ~halts (TM_from_str "1RB---_0LB1RC_0RD0LE_1LE1RC_0LF0RA_1RB1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0LD0RE_1RE1LC_0RF0LA_1LB1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_224_02 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0LE_1RE0LC_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_224_03 : ~halts (TM_from_str "1RB---_0LB1RC_1LD1RG_1RE0LE_0RC1LF_0LD0RE_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_224_04 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LD_1LE1RF_1LC1LC_0RG0RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_224_05 : ~halts (TM_from_str "1RB---_0LC---_0LD0RD_1RE1LG_0RF0LC_1LC0LA_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_0RD0LD_1LE1RG_0LF0RC_1RC0RA_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_224_06 : ~halts (TM_from_str "1RB---_0LC---_0LD0RD_1RE1LG_0RF0LC_1LC1LD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_224_07 : ~halts (TM_from_str "1RB---_0LC---_0LF0RD_0RE0LG_1LC1RF_1RD1LC_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_224_08 : ~halts (TM_from_str "1RB---_0LC---_0LF0RD_0RE0LG_1LC1RF_1RD1LC_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_224_09 : ~halts (TM_from_str "1RB---_0LC---_0LG0RD_1RE0LB_0RF0LC_1LC0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_0RG0LD_1LE0RB_0LF0RC_1RC0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_224_10 : ~halts (TM_from_str "1RB---_0LC---_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_224_11 : ~halts (TM_from_str "1RB---_0LC---_1RD0LD_0RE0LD_1LB1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_224_12 : ~halts (TM_from_str "1RB---_0LC---_1RD0LD_0RE1RB_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_224_13 : ~halts (TM_from_str "1RB---_0LC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_224_14 : ~halts (TM_from_str "1RB---_0LC---_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
