(* SBC7_16827.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16827) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16827_00 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1LG_0LA0RB_0RE1RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_16827_01 : ~halts (TM_from_str "1RB1RD_0RC0LE_0LD1RA_1RE---_1LF1RA_0LA1LG_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16827_02 : ~halts (TM_from_str "1RB1RD_0RC0LE_0LD1RG_0RE---_1LF1LE_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16827_03 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD0RG_0RB1RE_1LF0LA_1RC1LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16827_04 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1LG_0RB0RG_1LF---_0LA1LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16827_05 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1LG_1LE1RA_0LA0RF_0RG0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16827_06 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1RA_1LE1RG_0RG0RF_0RB0LC_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16827_07 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1RF_1RB0LF_---1RC_0RG1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16827_08 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1RG_0LE---_1LF1LF_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16827_09 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1RG_0LE---_1LF1RE_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16827_10 : ~halts (TM_from_str "1RB1RD_0RC0LE_1RD---_1LE1RF_1RB1LF_0LG0RF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RE_1LD---_1RE1LF_1LB1RF_0RG0LF_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16827_11 : ~halts (TM_from_str "1RB1RD_0RC0LE_1RD0LG_1LB0RF_0LA0LE_1RC1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16827_12 : ~halts (TM_from_str "1RB1RD_0RC0LE_1RD0LG_1LE0RF_0LA0LE_1RC1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16827_13 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD0RF_1LE0LB_1RC0LE_0RA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16827_14 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD0RG_1LE0RB_1RC1LA_0LA0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
