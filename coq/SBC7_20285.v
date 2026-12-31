(* SBC7_20285.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20285) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20285_00 : ~halts (TM_from_str "1RB1RF_0LC1LA_---1LD_1RC0LE_1LA0LB_1LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RA_---1RD_1LC0RE_1RA0RB_1RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20285_01 : ~halts (TM_from_str "1RB1RF_0LC1LA_---1LD_1RC0LE_1LA0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RA_---1RD_1LC0RE_1RA0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20285_02 : ~halts (TM_from_str "1RB1RF_0LC1LA_1RD0LD_0RE0RF_1LB1RC_0LE0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=110 d1a=- *)
Lemma sbc7_20285_03 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LE1LD_0LB0RF_0LF0LB_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1RE1RD_0RB0LF_0RF0RB_1LF0LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0] [0] [0;1;0] [1;1;0] [0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20285_04 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD0LD_0RE0RC_0LF1RA_1RG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LD0RD_0LE0LC_0RF1LA_1LG0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20285_05 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD0LD_0RE0RC_0LF1RA_1RG1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LD0RD_0LE0LC_0RF1LA_1LG1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20285_06 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0LA---_0RG0LD_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0RA---_0LG0RD_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20285_07 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0LA---_0RG0RE_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0RA---_0LG0LE_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20285_08 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_0LD1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_0RD1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20285_09 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_0LD1RG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_0RD1LG_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20285_10 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0LE1LF_1RA0LB_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20285_11 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_1LA1LF_1RA0LB_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20285_12 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1RD_0LB---_0RA0RD_0RG1RE_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20285_13 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE---_1RC0LC_0RG1RD_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20285_14 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE---_1RC0LC_0RG1RG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
