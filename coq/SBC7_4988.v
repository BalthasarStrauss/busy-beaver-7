(* SBC7_4988.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4988) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4988_00 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0RG_0LE---_1RC0LF_1LE1LF_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4988_01 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LE_1LC---_0LF0LG_1LA1RF_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RE_1RC---_0RF0RG_1RA1LF_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4988_02 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LE_1LC---_0RE1LF_1LA0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RE_1RC---_0LE1RF_1RA0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4988_03 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LE_1LC---_1LA1LF_0LB0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RE_1RC---_1RA1RF_0RB0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4988_04 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LE_1LC---_1LA1LF_0LC0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RE_1RC---_1RA1RF_0RC0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4988_05 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LE_1LC---_1LA1LF_0LC0LG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RE_1RC---_1RA1RF_0RC0RG_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4988_06 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LE_1LC---_1LA1LF_0RC0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RE_1RC---_1RA1RF_0LC0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4988_07 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LE_1LC---_1LA1LF_1LA0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RE_1RC---_1RA1RF_1RA0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4988_08 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LF_1LE---_1RF1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RF_1RE---_1LF1RF_1RA0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4988_09 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LF_1LE---_1RG1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RF_1RE---_1LG1RF_1RA0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4988_10 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LF_1LE0LE_0LG1LF_1LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RF_1RE0RE_0RG1RF_1RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_4988_11 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD0LE_1LC0RA_0LF---_1LD1LG_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD0RE_1RC0LA_0RF---_1RD1RG_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_4988_12 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD0LE_1LC0RA_0LF0LG_1LD0LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD0RE_1RC0LA_0RF0RG_1RD0RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;0;0] [0;0;0;1] [0;1;0;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_4988_13 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD0LE_1LC0RA_0LF0LG_1LD0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD0RE_1RC0LA_0RF0RG_1RD0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;0;0] [0;0;0;1] [0;1;0;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_4988_14 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD1RE_0LE0RG_1LC1LF_0LA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
