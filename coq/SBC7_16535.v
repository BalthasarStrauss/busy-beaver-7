(* SBC7_16535.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16535) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=01 *)
Lemma sbc7_16535_00 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1RE0LA_1LF---_0LB0LA_1LF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [1] [0] [1] [0] [1;0] [1;1] [1;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16535_01 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0LA_1RE0RB_1RF0LA_0LC---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16535_02 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0LA_1RE0RB_1RF0LA_0LE---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16535_03 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0LA_1RE0RB_1RF0LA_0LG---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16535_04 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0LA_1RE0RB_1RF1RF_0LC---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16535_05 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0LA_1RE0RB_1RF1RF_0LG---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16535_06 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0RF_1RE0RB_1RF0LA_0LE---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16535_07 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA1RF_1RE0RB_1RF0LA_0LE---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16535_08 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA1RF_1RE0RB_1RF0LA_0LG---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16535_09 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA1RF_1RE0RB_1RF1RF_0LG---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16535_10 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1RB_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16535_11 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1RB_0RE1LF_---1LF_0LA0LE_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RD1LB_0LE1RF_---1RF_0RA0RE_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16535_12 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG0LA_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16535_13 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0LE_0RE---_1LF1RA_0LF1RG_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_16535_14 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD---_0RE0RF_1LE0LF_0LA0LF_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD---_0LE0LF_1RE0RF_0RA0RF_1LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.
