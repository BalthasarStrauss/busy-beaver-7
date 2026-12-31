(* SBC7_18424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18424_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18424_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18424_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18424_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18424_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18424_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18424_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18424_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RE0LD_0LC1LB_1LG---_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18424_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RG0LE_1LD1RF_0LD---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18424_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RB0LE_1RF1LE_1RC0LG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18424_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC0LE_0LF0LE_0RC1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18424_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC0LE_0LF0LE_0RC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18424_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC1LE_0RA1RF_0RC0LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18424_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC1LE_0RG1RF_0RC0LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_18424_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RG_0RE0LE_1RF1LA_0LA---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0;0] 15000%N. Qed.
