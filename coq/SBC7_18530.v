(* SBC7_18530.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18530) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18530_00 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0RE1LD_0RC1LF_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18530_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0RE1RA_0RC1LF_0LA0RB_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18530_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0RE1RF_0RC1LF_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18530_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LD_1LE0RG_0RA0LF_1LC1LB_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18530_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LA1RF_0LF0LG_1RB0LG_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18530_05 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LA1RF_0LF0LG_1RB0LG_1RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18530_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LA1RF_0LF1LD_1RB0LG_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18530_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LA1RF_0LF1LD_1RB0LG_1RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18530_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LA1RF_0LF1RE_1RB0LG_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18530_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LA1RF_0LF1RE_1RB0LG_1RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18530_10 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RD1LF_0RF0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18530_11 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RE1LF_0RF0LG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18530_12 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RE1LF_0RF0LG_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18530_13 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RE1LF_0RF0LG_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18530_14 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LA_1LE1RF_1RC1LE_0RD0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
