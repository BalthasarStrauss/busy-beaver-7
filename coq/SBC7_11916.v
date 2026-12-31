(* SBC7_11916.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11916) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_11916_00 : ~halts (TM_from_str "1RB1RF_0LC1LF_0LE0LD_1LB0RE_1RF0RG_0RA0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11916_01 : ~halts (TM_from_str "1RB1RF_0LC1LF_0RG1LD_1LE---_1RF1LB_1LC0RA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RF_0LG1RD_1RE---_1LF1RB_1RC0LA_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11916_02 : ~halts (TM_from_str "1RB1RF_0LC1LF_1LA1RD_1RE1LA_0RC0LG_0RE0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11916_03 : ~halts (TM_from_str "1RB1RF_0LC1LF_1RE1RD_0LD1LB_0RA0RD_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11916_04 : ~halts (TM_from_str "1RB1RF_0LC1LF_1RF1LD_1LE0LF_0RD1LG_1LC0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RF_1LF1RD_1RE0RF_0LD1RG_1RC0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11916_05 : ~halts (TM_from_str "1RB1RF_0LC1LG_---1LD_1RE0LF_1RA1LE_0RG0RA_0LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11916_06 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LA1RD_0RE0RF_1LC0RC_0LB---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_0RA1LD_0LE0LF_1RC0LC_0RB---_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11916_07 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LA1RD_0RE0RF_1LC0RC_0LB---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_0RA1LD_0LE0LF_1RC0LC_0RB---_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11916_08 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LF0LD_0RE1LC_1LC---_1RG1RE_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11916_09 : ~halts (TM_from_str "1RB1RF_0LC1LG_0RE1LD_1LE0LB_1RA1LE_0RB0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11916_10 : ~halts (TM_from_str "1RB1RF_0LC1LG_0RE1LD_1RE0LB_1RA1LE_0RB0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11916_11 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LE0RD_1RC---_0LA1RE_1LB0LF_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1RE0LD_1LC---_0RA1LE_1RB0RF_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11916_12 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LE1LD_1LB1LG_1RF---_1LC0RA_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1RE1RD_1RB1RG_1LF---_1RC0LA_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11916_13 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LE1RD_0RC0LE_0LA0RA_0LB---_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1RE1LD_0LC0RE_0RA0LA_0RB---_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11916_14 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RC1LD_1LE0RA_0LC1LB_0RA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LC1RD_1RE0LA_0RC1RB_0LA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
