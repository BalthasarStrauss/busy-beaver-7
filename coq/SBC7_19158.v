(* SBC7_19158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19158_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RF_---0LE_1LB1LC_1RG1RE_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19158_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_---1LE_1RG0LF_0RG1RA_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19158_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_1LA1LE_1RG0LF_0RG1RA_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19158_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0RA_0LE1LE_1LB0RC_1LB0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19158_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0RA_0LE1LE_1LB0RC_1LG0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19158_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0RA_0LE1LE_1LB0RE_0RD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19158_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0RA_0LE1LE_1LB0RG_0RD0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19158_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0RA_0LE1LE_1LB0RG_1LB0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19158_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0RA_0LE1LE_1LB1RG_1LB0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19158_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0RA_0LE1LF_1LB0RC_1LB0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19158_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_0RG0RE_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19158_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RG0RG_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19158_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RG0RG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19158_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RG0RG_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19158_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RG0RG_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
