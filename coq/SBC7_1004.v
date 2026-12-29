(* SBC7_1004.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1004) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1004_00 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LG_1RE0LF_1LF0RA_1LD0LF_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1004_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RD_1LE1RB_0LC1LF_1RB0LE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LD_1RE1LB_0RC1RF_1LB0RE_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1004_02 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RD_1LE1RB_0LC1LF_1RB0LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LD_1RE1LB_0RC1RF_1LB0RE_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1004_03 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RE_0LC1LF_1LD1RB_1RB0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LE_0RC1RF_1RD1LB_1LB0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1004_04 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RE_0LC1LF_1LD1RB_1RB0LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LE_0RC1RF_1RD1LB_1LB0RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1004_05 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1004_06 : ~halts (TM_from_str "1RB---_1RC1LB_0LD1RF_1LA1LE_1RB0LD_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1004_07 : ~halts (TM_from_str "1RB---_1RC1LB_0LD1RF_1RA1LE_1RD0LD_1RE0RG_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1004_08 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LE_1LE0RE_0LF0RE_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0RE_1RE0LE_0RF0LE_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1004_09 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LE_1LE0RE_0LF1RC_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0RE_1RE0LE_0RF1LC_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1004_10 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LE_1LE0RE_0LF1RC_1RD1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0RE_1RE0LE_0RF1LC_1LD1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1004_11 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LE_1LE1LF_0LF0RF_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1004_12 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LE_1LE1RC_0LF0RB_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0RE_1RE1LC_0RF0LB_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1004_13 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RD_1LE1RB_0LF1LG_0LA0LE_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LD_1RE1LB_0RF1RG_0RA0RE_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1004_14 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RD_1LE1RB_0LF1LG_0LA0LE_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LD_1RE1LB_0RF1RG_0RA0RE_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
