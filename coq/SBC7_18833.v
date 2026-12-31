(* SBC7_18833.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18833) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18833_00 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_0LE---_1LC0LG_0LA1RG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18833_01 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_0LE---_1LC0LG_0LE1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_18833_02 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_0LE---_1LC0LG_0LG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18833_03 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_0LE---_1LC0LG_1LC1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18833_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_0LE---_1LC0LG_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18833_05 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LG0LD_1RA0LB_0RE1RF_1LD0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18833_06 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LG0LD_1RA0LE_1LC1RF_1LD0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18833_07 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RB0LD_1LB1LF_0RF1RA_0RA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1LB0RD_1RB1RF_0LF1LA_0LA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18833_08 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RA0LD_1LE1LE_1LF0LG_0LB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LA0RD_1RE1RE_1RF0RG_0RB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18833_09 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RB0LD_1LE0RF_1LC0LG_1RB1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LB0RD_1RE0LF_1RC0RG_1LB1LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18833_10 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_1LF0RF_0RF0LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18833_11 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LC_1LF1RC_1RC0LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18833_12 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LC_1LF1RC_1RC1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18833_13 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LG_0LF1RC_1LC0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18833_14 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LG_0LF1RC_1LC0RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
