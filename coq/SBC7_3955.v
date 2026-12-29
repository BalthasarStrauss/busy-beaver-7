(* SBC7_3955.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3955) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3955_00 : ~halts (TM_from_str "1RB0LF_1LC0LF_0LE0LD_0RC1LG_1RA---_0LD0RE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_0RE0RD_0LC1RG_1LA---_0RD0LE_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3955_01 : ~halts (TM_from_str "1RB0LF_1LC0LF_0LE0LD_0RC1LG_1RA---_0LD0RE_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_0RE0RD_0LC1RG_1LA---_0RD0LE_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3955_02 : ~halts (TM_from_str "1RB0LF_1LC0LF_0LE0LD_0RC1LG_1RA---_0LD0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_0RE0RD_0LC1RG_1LA---_0RD0LE_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_3955_03 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0LD_1LE0LG_0RE1LA_1RC0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_3955_04 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0LD_1LE0LG_1RA1LA_1RC0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_3955_05 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0LD_1LE0LG_1RB1LA_1RC0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_3955_06 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0LD_1LE1LG_0RE1LA_1RC0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_3955_07 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0LD_1LE1LG_1RA1LA_1RC0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_3955_08 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0LD_1LE1LG_1RB1LA_1RC0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3955_09 : ~halts (TM_from_str "1RB0LF_1LC0LF_1LA1RD_0LD0RE_1RC---_0LG0LA_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_1RA1LD_0RD0LE_1LC---_0RG0RA_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3955_10 : ~halts (TM_from_str "1RB0LF_1LC0LF_1LD0RD_0RG0LE_1LA---_0LC1RE_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_1RD0LD_0LG0RE_1RA---_0RC1LE_1LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3955_11 : ~halts (TM_from_str "1RB0LF_1LC0LF_1LD1LC_1RE0LB_1LE0RA_0RD0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_1RD1RC_1LE0RB_1RE0LA_0LD0RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3955_12 : ~halts (TM_from_str "1RB0LF_1LC0LF_1LD1LC_1RE0LG_1RG1RB_---0RD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_1RD1RC_1LE0RG_1LG1LB_---0LD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3955_13 : ~halts (TM_from_str "1RB0LF_1LC0LF_1LF0RD_0LA0LE_0RC---_0LG0RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_1RF0LD_0RA0RE_0LC---_0RG0LG_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3955_14 : ~halts (TM_from_str "1RB0LF_1LC0LF_1RA0LD_0RE1LG_0LC---_0LD0RC_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_1LA0RD_0LE1RG_0RC---_0RD0LC_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
