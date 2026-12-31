(* SBC7_19159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19159_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RF1RA_1RG0RE_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19159_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RF1RA_1RG0RE_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19159_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RF1RA_1RG0RE_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19159_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RF1RA_1RG0RE_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19159_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF1LE_0RB1LG_1RA0RD_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19159_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF1LE_1LD0LG_1RA0RB_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [0] [1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_19159_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0LE_1RF1LC_1LC1RC_1RA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19159_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RC_0RD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19159_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RE_0RD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19159_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RG_0RD0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19159_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RG_1LB0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19159_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB1RG_1LB0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19159_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LG1LE_1LB---_0RD0RB_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19159_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LG1LE_1LB---_0RD0RB_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19159_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LG1LE_1LB---_0RD0RB_1LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.
