(* SBC7_18127.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18127) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18127_00 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD1RF_1RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18127_01 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RG_1LE1RF_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18127_02 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LE0RF_1RE0LF_0RG0LA_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18127_03 : ~halts (TM_from_str "1RB0LB_0RC0LC_0LD0RG_1LE0RE_0LA1RF_0RD0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18127_04 : ~halts (TM_from_str "1RB0LB_0RC0LC_0LD1RG_1LE0RE_0LA1RF_0RD0RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [1] [1] [0;0;1] [1] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18127_05 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_1RC1LF_1RC0RG_---0LA_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18127_06 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_1RC1LG_0LF0RF_0LB1RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18127_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_0LD1RG_1LE0RE_0LA1RF_0RD0RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [1] [1] [0;0;1] [1] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18127_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA1LA_0RF0RG_1RA0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18127_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0LE_0RF---_1RG0RB_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_18127_10 : ~halts (TM_from_str "1RB0LB_0RC0LE_0RD0RA_1LD1RB_1LB1LF_1RD0LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18127_11 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1RA_0LA1LD_0RF1RE_0RD1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18127_12 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1LB0RF_0LA1RA_1LG0RG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18127_13 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0LG_0RE0LB_1LF1RG_1LA1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18127_14 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RC_0RE0LB_1LF1RG_1LA1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.
