(* SBC7_16670.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16670) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16670_00 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA1LD_0RE0LC_1RF0RF_0LF1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16670_01 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA1LD_1LF0LC_1RF0LF_0LF1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_16670_02 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD1RG_0RA0LE_1RF0LC_1RB0RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16670_03 : ~halts (TM_from_str "1RB1RC_0LA0RE_1RD0LD_1LC0LE_0RF1RG_1LD0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16670_04 : ~halts (TM_from_str "1RB1RC_0LA0RE_1RD0LF_1LE0RA_0RD1LA_1LC0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16670_05 : ~halts (TM_from_str "1RB1RC_0LA0RE_1RD0LF_1LE0RA_0RD1LA_1LC1LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16670_06 : ~halts (TM_from_str "1RB1RC_0LA0RE_1RD1LE_1LC0RG_0LF0RC_0RB0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16670_07 : ~halts (TM_from_str "1RB1RC_0LA0RF_0LD---_0RG0LE_0RF1RC_1LC1RD_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16670_08 : ~halts (TM_from_str "1RB1RC_0LA0RF_0RD0LC_1LE1RA_1LA1LG_0LD1RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16670_09 : ~halts (TM_from_str "1RB1RC_0LA0RF_0RD0LC_1LE1RG_1LA---_0RD1LC_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16670_10 : ~halts (TM_from_str "1RB1RC_0LA0RF_0RD0LC_1LE1RG_1LA---_0RD1RG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16670_11 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LA0LD_1LE0RD_0LC---_1RG1RE_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16670_12 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD---_1LE0LD_1RB0RG_1RE1RA_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16670_13 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD---_1RG1LE_0RF1RB_0RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16670_14 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD---_1RG1LE_0RF1RB_0RG0LC_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
