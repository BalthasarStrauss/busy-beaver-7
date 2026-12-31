(* SBC7_14945.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14945) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14945_00 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_1RE0LD_1RF1RG_0LG1LA_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14945_01 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB0RF_1LE1LE_1LB1RG_1RD0RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14945_02 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB1RE_1LB1RD_1RF1RG_0RB0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14945_03 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LD---_1RE0LD_1RF1RG_0LG1LA_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14945_04 : ~halts (TM_from_str "1RB0RE_1RC0LD_0RD0LF_1RE1RG_1LC0LA_0LB0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14945_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RG_1RE0LB_1LF1LC_1RG1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A E [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001110 d1a=- *)
Lemma sbc7_14945_06 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1LA_1RD1LE_1LC1RF_1RG0RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F E [1] [1] [0;1;1] [1] [0;0;1;0;1;0] [0;0;1;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14945_07 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD1LE_0LE1LC_1RF1LG_0RC0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD1RE_0RE1RC_1LF1RG_0LC0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14945_08 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0LG_1LB1LE_1LC1RF_---0RA_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14945_09 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14945_10 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14945_11 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14945_12 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14945_13 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LF1LA_1RG1LC_1RF1RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14945_14 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0RA1RE_0RF0LG_1LG1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
