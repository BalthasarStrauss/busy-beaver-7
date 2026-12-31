(* SBC7_14877.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14877) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14877_00 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD---_0LE1RA_1RF0LB_0RG0RD_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14877_01 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD0RG_1RA1RF_1LC1RB_0RE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14877_02 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1LG_0LA0RE_0LF0RG_0LB1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14877_03 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1LG_0LA0RF_0LF---_0LB0RB_0RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14877_04 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1LG_0LA0RG_0LF---_0LB1RA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14877_05 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1LG_0LA1LC_0LF0RG_0LB1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14877_06 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1LG_0LA1LF_0LF0RG_0LB1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14877_07 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1LG_0LA1RC_0LF---_0LB1RA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14877_08 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA0RF_0LF---_0LG0RB_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14877_09 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA0RF_0LF---_0LG0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14877_10 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA0RF_0LF---_1RG0RB_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14877_11 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA0RF_1LF---_0RG0RB_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14877_12 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA0RF_1LF---_1RG0RB_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14877_13 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA0RF_1LF0LG_1RE0RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14877_14 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA0RG_0LF---_1RE0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
