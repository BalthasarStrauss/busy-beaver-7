(* SBC7_13598.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13598) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13598_00 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD1RF_1LA1RE_1LA0RC_0RG0LE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13598_01 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD1RF_1LA1RE_1LA0RC_0RG0LE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13598_02 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD1RF_1LA1RE_1LA0RC_1RG0LE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13598_03 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD1RG_1LA1RE_1LF0RC_---0LD_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13598_04 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD1RG_1LA1RE_1LF0RC_---0LD_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13598_05 : ~halts (TM_from_str "1RB0LD_0LC---_0LA1RD_0RE0LD_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13598_06 : ~halts (TM_from_str "1RB0LD_0LC---_0LA1RD_0RE1LC_1LC1RF_0RG0RB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13598_07 : ~halts (TM_from_str "1RB0LD_0LC---_0LA1RD_0RE1LF_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13598_08 : ~halts (TM_from_str "1RB0LD_0LC---_0LA1RD_0RE1LG_1LC1RF_0RG0RB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13598_09 : ~halts (TM_from_str "1RB0LD_0LC---_0LA1RD_0RE1RC_1LC1RF_0RG0RB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13598_10 : ~halts (TM_from_str "1RB0LD_0LC---_0LA1RD_0RE1RC_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13598_11 : ~halts (TM_from_str "1RB0LD_0LC---_0LA1RD_0RE1RF_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13598_12 : ~halts (TM_from_str "1RB0LD_0LC---_0LA1RD_0RE1RG_1LC1RF_0RG0RB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13598_13 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13598_14 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
