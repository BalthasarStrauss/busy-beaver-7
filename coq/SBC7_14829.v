(* SBC7_14829.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14829) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14829_00 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RF_0RB0RF_---0LC_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14829_01 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RF_0RB0RF_---0LC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14829_02 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RF_0RB0RF_---0LC_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14829_03 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RG_0RB0RF_---0LC_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14829_04 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RG_0RB1RF_---1LD_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14829_05 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE1RF_0RB1RF_---0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14829_06 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE1RG_0RB0RF_---0LC_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14829_07 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE1RG_0RB1RF_---1LD_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14829_08 : ~halts (TM_from_str "1RB0RE_0RC0LA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_14829_09 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD0RA_1LE---_0LG0LF_1LE1RE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD0LA_1RE---_0RG0RF_1RE1LE_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14829_10 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RE_0LA0RB_0LF1RF_0LB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14829_11 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA---_1LA---_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14829_12 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA---_1LA---_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14829_13 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA---_1LA0RB_1RG---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14829_14 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA---_1LA0RB_1RG0RD_0LF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
