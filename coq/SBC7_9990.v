(* SBC7_9990.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9990) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9990_00 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_1LE0LG_1RF0LD_0RF0RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9990_01 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_1LE0LG_1RF0LD_1RB0RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9990_02 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_1LE0LG_1RF0LD_1RB0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9990_03 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RD1LD_0LE0LE_1LA0RA_0LG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LD1RD_0RE0RE_1RA0LA_0RG---_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9990_04 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RD1LD_0LE0LE_1LA0RA_0LG---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LD1RD_0RE0RE_1RA0LA_0RG---_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9990_05 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RD1LD_0LE0LE_1LA0RA_0LG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LD1RD_0RE0RE_1RA0LA_0RG---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9990_06 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RD1LD_0LE0LE_1LA1RF_0LG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LD1RD_0RE0RE_1RA1LF_0RG---_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_9990_07 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LB1LE_0LF0RA_0RB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LE0RD_1RB1RE_0RF0LA_0LB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_9990_08 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LB1LF_0LF0RA_0RB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LE0RD_1RB1RF_0RF0LA_0LB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_9990_09 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LB1LF_0LG0RA_0RB---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LE0RD_1RB1RF_0RG0LA_0LB---_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_9990_10 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LB1LF_0LG0RA_0RB---_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LE0RD_1RB1RF_0RG0LA_0LB---_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_9990_11 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LB1RG_0LF0RA_0RD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LE0RD_1RB1LG_0RF0LA_0LD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9990_12 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LC1RG_0LG0RF_0LC---_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9990_13 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LC1RG_1LD0RF_0LC---_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9990_14 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LC1RG_1RB0RF_0LC---_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
