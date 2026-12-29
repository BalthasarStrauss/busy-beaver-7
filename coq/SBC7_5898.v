(* SBC7_5898.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5898) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5898_00 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LG_0RF1RA_1RA0RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RG_0LF1LA_1LA0LF_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5898_01 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LG_0RF1RA_1RG0RD_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RG_0LF1LA_1LG0LD_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5898_02 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LG_0RF1RA_1RG0RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RG_0LF1LA_1LG0LF_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5898_03 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LG_1LF1RA_0RF0RD_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RG_1RF1LA_0LF0LD_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5898_04 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LG_1RF1RA_1LA0LA_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RG_1LF1LA_1RA0RA_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5898_05 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0RF_0RD0LE_0LG1LF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0LF_0LD0RE_0RG1RF_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5898_06 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0RF_0RD1RA_0LG1LF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0LF_0LD1LA_0RG1RF_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_5898_07 : ~halts (TM_from_str "1RB0RE_1LC---_1LE0RD_1RG0LB_1RF0LA_0LC1RE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5898_08 : ~halts (TM_from_str "1RB0RE_1LC---_1LF0RD_0RE0LE_1LC1RG_1RA0RD_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=011 *)
Lemma sbc7_5898_09 : ~halts (TM_from_str "1RB0RE_1LC---_1LF1LD_1RA0LB_1RA0RD_1LG0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RF1RD_1LA0RB_1LA0LD_1RG0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5898_10 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1RD_0LE0LD_1RF1LB_0RG0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RG1LD_0RE0RD_1LF1RB_0LG0RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5898_11 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LB_1RF1LF_0RC0RG_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5898_12 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LB_1RF1LG_0RC0RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5898_13 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LD_1RF1LF_0RC0RG_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5898_14 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LD_1RF1LG_0RC0RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
