(* SBC7_18356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18356_00 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18356_01 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18356_02 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18356_03 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0LD_0LE0RF_1LA1RE_0RG1RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18356_04 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LB0LG_1LF0RA_0RE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18356_05 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RF1LD_0RD0LE_1LA---_1RG0RF_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18356_06 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RF1LD_0RD0LE_1LA0RC_1RE0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18356_07 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RG1LD_0RD0LE_1LA0RC_1RE---_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18356_08 : ~halts (TM_from_str "1RB0LC_0RC---_0RD0RG_1RE0LF_0LF1RG_1LD1RF_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18356_09 : ~halts (TM_from_str "1RB0LC_0RC---_0RD0RG_1RE0LF_1LD1RG_1LD1RE_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18356_10 : ~halts (TM_from_str "1RB0LC_0RC---_0RD0RG_1RE0LF_1LD1RG_1LD1RF_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18356_11 : ~halts (TM_from_str "1RB0LC_0RC---_0RD1LE_1LB1RA_0LF---_0LA0RG_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18356_12 : ~halts (TM_from_str "1RB0LC_0RC---_0RD1LE_1LB1RA_0LF0RB_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18356_13 : ~halts (TM_from_str "1RB0LC_0RC---_0RD1LE_1LB1RA_0LF0RG_0LA0RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18356_14 : ~halts (TM_from_str "1RB0LC_0RC---_0RD1LE_1LB1RA_0LF1LF_0LA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
