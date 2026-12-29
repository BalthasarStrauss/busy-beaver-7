(* SBC7_517.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 517) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_517_00 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RE_0LE0RB_1LF0RD_1RD1LA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LE_0RE0LB_1RF0LD_1LD1RA_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_517_01 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LD1LE_0LA0LA_1LB1RF_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RD1RE_0RA0RA_1RB1LF_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_517_02 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LD1LE_0LA0RD_1LB1RF_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RD1RE_0RA0LD_1RB1LF_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_517_03 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LD1LE_1RC0LA_1LB1RF_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RD1RE_1LC0RA_1RB1LF_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_517_04 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LD_1LB1LC_0LA0RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RD_1RB1RC_0RA0LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_517_05 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RG_0LE0RA_1LF0LE_0LG0RD_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_517_06 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RB_0LE0LD_1RB1LF_0LB1LA_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LB_0RE0RD_1LB1RF_0RB1RA_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_517_07 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RB_0LE0LF_0RB1RF_0LB1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LB_0RE0RF_0LB1LF_0RB1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_517_08 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RC_1RC1LE_1LF0LD_1LA0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LC_1LC1RE_1RF0RD_1RA0LG_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_517_09 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RC_1RC1LE_1LF0LD_1LA0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LC_1LC1RE_1RF0RD_1RA0LG_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_517_10 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RE_0LE0LG_1RF1LD_0RC0RB_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_517_11 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RE_0LE0RA_1RF0LB_0LF1RB_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_517_12 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RE_0LE0RA_1RF0LB_0LF1RB_0RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_517_13 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RE_0LE0RA_1RF0LB_0RC1RB_0LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_517_14 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RE_0LE0RA_1RF0LB_0RC1RB_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
