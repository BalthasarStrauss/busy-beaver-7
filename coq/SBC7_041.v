(* SBC7_041.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 41) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_041_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RG_1RE1LF_1LD1RE_1LG0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1LG_1LE1RF_1RD1LE_1RG0RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_041_01 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LG_1LF0RE_0LF1LA_0RC0LA_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RG_1RF0LE_0RF1RA_0LC0RA_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_041_02 : ~halts (TM_from_str "1RB---_0LB1RC_0LD0RE_1RE0LE_0RF1RC_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_041_03 : ~halts (TM_from_str "1RB---_0LB1RC_0LD0RE_1RE1LC_0RF0LF_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_041_04 : ~halts (TM_from_str "1RB---_0LB1RC_0LD0RF_1RF1RE_1LC1RG_0RE0LE_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_041_05 : ~halts (TM_from_str "1RB---_0LB1RC_0LD0RG_1RF1LE_0LC0RF_0RA0RC_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0RD0LG_1LF1RE_0RC0LF_0LA0LC_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_041_06 : ~halts (TM_from_str "1RB---_0LB1RC_0RD0RE_0LE0RF_1LF---_0LG1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_041_07 : ~halts (TM_from_str "1RB---_0LB1RC_0RD0RE_0LE0RF_1LF0RA_0LG1RC_1RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_041_08 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RG_1RE0LD_1LF0RB_1RB1LD_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_041_09 : ~halts (TM_from_str "1RB---_0LC---_0LD1LD_0RE0LF_1LF1RD_0LG0RA_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_0RD1RD_0LE0RF_1RF1LD_0RG0LA_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_041_10 : ~halts (TM_from_str "1RB---_0LC---_0RG0LD_1RE0LE_0RF1RA_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_041_11 : ~halts (TM_from_str "1RB---_0LC---_1LE1RD_0RC0LE_0LF0RA_1RB1LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_041_12 : ~halts (TM_from_str "1RB---_0LC---_1LE1RD_0RC0LE_0LF0RA_1RB1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_041_13 : ~halts (TM_from_str "1RB---_0LC---_1LE1RD_0RC0LE_0LF0RA_1RD1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_1RE1LD_0LC0RE_0RF0LA_1LD1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_041_14 : ~halts (TM_from_str "1RB---_0LC---_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
