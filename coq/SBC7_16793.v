(* SBC7_16793.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16793) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16793_00 : ~halts (TM_from_str "1RB1RC_1RC0LF_0RD0LC_1LE1RF_1LA0RG_0RE1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16793_01 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RE_1RG1LA_0RG0LC_---0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16793_02 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RE_1RG1LA_0RG0LC_---1LD_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16793_03 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RE_1RG1LA_0RG0LC_---1LD_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16793_04 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RE_1RG1LA_0RG1LA_---0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16793_05 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RE_1RG1LA_0RG1LA_---1LD_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16793_06 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD1RG_1LB1RE_0RA1RD_0LA1LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16793_07 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RE_1RF1LA_0RF0LE_0LC0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16793_08 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RE_1RF1LA_0RF0LE_0LC0RB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16793_09 : ~halts (TM_from_str "1RB1RC_1RC0RA_0LD1RE_1RA0LC_1LD1RF_0RG0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16793_10 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD1RF_1RA0LE_0LD1RC_1RG0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16793_11 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD1RF_1RA0LE_0LD1RC_1RG0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16793_12 : ~halts (TM_from_str "1RB1RC_1RC0RB_0LD0RG_0LA1RE_1LF0LG_---0LE_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16793_13 : ~halts (TM_from_str "1RB1RC_1RC0RB_1LD0RF_---0LE_1LD0LF_1RA0LG_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16793_14 : ~halts (TM_from_str "1RB1RC_1RC0RB_1LD0RF_---0LE_1LD0LF_1RA0LG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.
