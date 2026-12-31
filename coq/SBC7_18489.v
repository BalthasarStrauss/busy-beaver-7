(* SBC7_18489.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18489) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18489_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB1RE_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18489_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB1RE_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_18489_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB1RE_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_18489_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LB1RD_0LA0LF_1LA---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18489_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LF1LA_0LF---_1RB1RA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18489_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LF1LA_0LF---_1RB1RA_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18489_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LF1LA_0LF---_1RB1RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18489_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RA_0LE0LD_0RF1RC_1LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18489_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RA_0LE0LD_0RF1RG_1LB0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18489_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RA_0LE0LD_0RF1RG_1LB0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18489_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RA_1RE0LD_0LF0RB_1LG1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18489_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RA_1RE0LD_0LF0RG_1LB1LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18489_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD---_0LA1LE_1RG1RF_0RC0RB_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18489_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD1RF_0RE1RD_1LF1RC_0LG---_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18489_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_1LA0LE_0RF1RC_1RG0RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
