(* SBC7_20038.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20038) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_20038_00 : ~halts (TM_from_str "1RB1RB_0RC0RB_0LD0RF_1LE0LG_0RA0LD_1RA0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_20038_01 : ~halts (TM_from_str "1RB1RB_0RC0RB_0LD0RG_0LE0LF_0RA0RF_1LC---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20038_02 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD1RE_0LE1LA_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20038_03 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD1LC_1LE0LA_1LG0LF_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_0RD1RC_1RE0RA_1RG0RF_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20038_04 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD1LC_1LE1LA_0RA0LF_1LG---_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_0RD1RC_1RE1RA_0LA0RF_1RG---_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20038_05 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD1LC_1LE1LA_0RA0LF_1LG---_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_0RD1RC_1RE1RA_0LA0RF_1RG---_1RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20038_06 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD1LC_1LE1LA_0RA0LF_1LG---_1RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_0RD1RC_1RE1RA_0LA0RF_1RG---_1LC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20038_07 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD1LG_1LE---_1RA0LF_1LC1LF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_0RD1RG_1RE---_1LA0RF_1RC1RF_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20038_08 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD1LG_1LE---_1RA0LF_1LC1LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_0RD1RG_1RE---_1LA0RF_1RC1RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20038_09 : ~halts (TM_from_str "1RB1RB_0RC0RF_0LD1RD_1LE---_1RF0LC_0RA1RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20038_10 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD0RA_0LE0LG_1RA0LC_1RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20038_11 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD0RA_0LE0LG_1RA0LC_1RG---_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20038_12 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD0RA_0LE1LC_1RA0LC_1RE0RG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20038_13 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD1RE_0LE1LA_1RB0LB_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20038_14 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD---_1LE0RG_0LF0LC_1RF0RD_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
