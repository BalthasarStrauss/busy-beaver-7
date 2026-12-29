(* SBC7_5907.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5907) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5907_00 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LE_1RG0RF_1RA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RE_1LG0LF_1LA0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5907_01 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LE_1RG0RF_1RA0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RE_1LG0LF_1LA0RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5907_02 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LG_---0RF_1RA0LD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RG_---0LF_1LA0RD_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5907_03 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LG_---0RF_1RA0LD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RG_---0LF_1LA0RD_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5907_04 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LG_---0RF_1RA0LF_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RG_---0LF_1LA0RF_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5907_05 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LG_---0RF_1RA0LF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RG_---0LF_1LA0RF_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5907_06 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LG_---1RF_0LG1RB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RG_---1LF_0RG1LB_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5907_07 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LE1RD_0RC1LA_0LF0RD_1RD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RE1LD_0LC1RA_0RF0LD_1LD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5907_08 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LF1RD_0RA1RE_0RC0LF_0LG---_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=110000 d1a=1 *)
Lemma sbc7_5907_09 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA0LD_0LB1LA_0RF0LA_1RG---_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;0] [1;1;0;0;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5907_10 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA0LD_1RA1LG_1RB1RF_0RD---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_5907_11 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE0LD_1RA1LG_1RB1RF_0RD---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5907_12 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1LE_0RF1RB_---1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5907_13 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1LE_0RF1RB_---1RG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5907_14 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1LE_0RF1RB_---1RG_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
