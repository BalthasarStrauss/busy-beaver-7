(* SBC7_18337.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18337) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18337_00 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LE_1RF0RB_0LA0RD_1RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18337_01 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LE_1RF0RB_0LA0RD_1RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18337_02 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LE_1RG0RB_0LA0RF_1RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18337_03 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LF_---0RB_0LA0RD_1RG0RF_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18337_04 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RC_1LA0RB_0RE0LF_1LG---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18337_05 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RG_1LA0RB_1RE0LF_1RB1LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18337_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1RG_1LA0RB_1RE0LF_1RB1LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18337_07 : ~halts (TM_from_str "1RB0LB_1RC1LF_0LD0LF_1RC0RE_1LF---_0LA0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18337_08 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD1LG_1LE1RB_0LB0RC_0LB1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18337_09 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD1LG_1LE1RB_0RB0RC_0LB1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18337_10 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0LF_1RC0RE_---1LF_0LA0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18337_11 : ~halts (TM_from_str "1RB0LB_1RC1RD_1RD---_1LE1RE_0RG0LF_0LA0LB_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18337_12 : ~halts (TM_from_str "1RB0LB_1RC1RD_1RD---_1LE1RE_0RG0LF_0LA1LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18337_13 : ~halts (TM_from_str "1RB0LB_1RC1RD_1RD---_1LE1RE_0RG0LF_0LA1RF_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18337_14 : ~halts (TM_from_str "1RB0LB_1RC1RD_1RD0RG_1LE1RE_0RC0LF_0LA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
