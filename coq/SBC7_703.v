(* SBC7_703.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 703) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_703_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_0RF1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_0LF1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_703_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_1LA1LG_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_1RA1RG_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_703_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_1LA1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_1RA1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_703_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_1RB0LD_1RB1RF_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_1LB0RD_1LB1LF_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_703_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_1RF1LG_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_1LF1RG_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_703_05 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_1RF1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_1LF1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_703_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LB1LD_1LE0RF_0LF0LB_1RG0LD_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RB1RD_1RE0LF_0RF0RB_1LG0RD_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_703_07 : ~halts (TM_from_str "1RB---_1LC0RF_1LB1LD_1LE0RF_0LF0LB_1RG0LD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RB1RD_1RE0LF_0RF0RB_1LG0RD_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_703_08 : ~halts (TM_from_str "1RB---_1LC0RF_1LC0LD_1LE1RC_1RB0LF_1LD1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RC0RD_1RE1LC_1LB0RF_1RD1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_703_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0RE0LG_0RA1LA_1RD1RG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0LE0RG_0LA1RA_1LD1LG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_703_10 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0RE1LF_0RA1LA_1RD1RG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0LE1RF_0LA1RA_1LD1LG_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_703_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_1LE0LC_0LF1RG_0RA0RE_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_1RE0RC_0RF1LG_0LA0LE_0LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_703_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LF_0RA1RA_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0RF_0LA1LA_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_703_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LG_1RA0LB_0RD0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0RG_1LA0RB_0LD0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_703_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LG_1RA0LB_0RD0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0RG_1LA0RB_0LD0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
