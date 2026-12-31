(* SBC7_18985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18985_00 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE1RF_0RC0RB_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18985_01 : ~halts (TM_from_str "1RB0RE_0LC---_1LG0LD_1RE0LE_0RF0RB_1LG1RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18985_02 : ~halts (TM_from_str "1RB0RE_0LC---_1LG0RD_1RE0LE_0RF0RB_1LG1RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18985_03 : ~halts (TM_from_str "1RB0RE_0LC---_1LG1RD_0LA1RB_1RF0LC_1LG0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RG1LD_0RA1LB_1LF0RC_1RG0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18985_04 : ~halts (TM_from_str "1RB0RE_0LC---_1LG1RD_1RE0LE_0RF0RB_1LG1RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18985_05 : ~halts (TM_from_str "1RB0RE_0LC---_1RA0LD_1LC0LD_1RF1LF_0RC0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18985_06 : ~halts (TM_from_str "1RB0RE_0LC---_1RA0LD_1LC1RD_1RF0LD_1RC0RG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18985_07 : ~halts (TM_from_str "1RB0RE_0LC---_1RA1LD_0RE0LF_1RF0LF_1LC0RG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18985_08 : ~halts (TM_from_str "1RB0RE_0LC---_1RA1LD_1RE0LG_1RG0LF_0RA1LC_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18985_09 : ~halts (TM_from_str "1RB0RE_0LC---_1RE0LD_0LC1RF_0RF1RF_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18985_10 : ~halts (TM_from_str "1RB0RE_0LC---_1RE0LD_1LC1RD_1RG1RF_1RA0LA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_18985_11 : ~halts (TM_from_str "1RB0RE_0LC---_1RE1LD_1LB1LF_0RF1RG_0LA1RE_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18985_12 : ~halts (TM_from_str "1RB0RE_0LC---_1RF0LD_0RE0LD_1LB0RF_0RG1LA_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18985_13 : ~halts (TM_from_str "1RB0RE_0LC---_1RF0LD_0RE0LD_1LB0RF_0RG1LA_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18985_14 : ~halts (TM_from_str "1RB0RE_0LC---_1RF0LD_0RE0LF_0LF0RF_0RG1LA_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
