(* SBC7_1798.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1798) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1798_00 : ~halts (TM_from_str "1RB0LC_0LB0RC_0LD1RF_0RE0LG_1RF1LB_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_0RD1LF_0LE0RG_1LF1RB_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1798_01 : ~halts (TM_from_str "1RB0LC_0LB0RC_0RD1RA_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1798_02 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RE_1LA0LF_1RC0RG_0RA---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1798_03 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RG_0LE1LF_1RC0RD_1LA---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD0LG_0RE1RF_1LC0LD_1RA---_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1798_04 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RG_0LE1LF_1RC0RD_1LA---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD0LG_0RE1RF_1LC0LD_1RA---_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1798_05 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RG_0LE1LF_1RC1RC_1LA---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD0LG_0RE1RF_1LC1LC_1RA---_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1798_06 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RG_0LE1LF_1RC1RC_1LA---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD0LG_0RE1RF_1LC1LC_1RA---_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1798_07 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RG_0LE1LF_1RD1RC_1LA---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD0LG_0RE1RF_1LD1LC_1RA---_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1798_08 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RG_0LE1LF_1RD1RC_1LA---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD0LG_0RE1RF_1LD1LC_1RA---_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1798_09 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RG_1LE1LF_1LF1LF_1LA---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD0LG_1RE1RF_1RF1RF_1RA---_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1798_10 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RG_1LE1LF_1LF1LF_1LA---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD0LG_1RE1RF_1RF1RF_1RA---_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1798_11 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD1RE_1LA0LD_0LE0RF_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD1LE_1RA0RD_0RE0LF_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1798_12 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD1RE_1LA0LF_0LE0RF_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD1LE_1RA0RF_0RE0LF_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1798_13 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD1RF_1LE0LC_1RC1LG_0RA0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1798_14 : ~halts (TM_from_str "1RB0LC_0LB0RC_1RD0LF_1RE0RG_1LA1RC_1LC1LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
