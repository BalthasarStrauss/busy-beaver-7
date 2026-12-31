(* SBC7_17036.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17036) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17036_00 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1RG_0LA0RB_0LF---_1RD0LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17036_01 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1RG_0LA0RE_0LF---_0RB0LB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17036_02 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1RG_0LA0RE_0LF---_0RB0LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17036_03 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1RG_0LA0RE_0LF0RB_---0LB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17036_04 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1RG_0LA0RF_0LF---_0RC0LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17036_05 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1RG_0LE---_0RF0LB_0LA0RB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17036_06 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1RG_0LE---_0RF0LB_0LA0RB_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17036_07 : ~halts (TM_from_str "1RB1RE_0RC1LE_0LD---_1LE1LF_0RG1RF_1RG0LD_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17036_08 : ~halts (TM_from_str "1RB1RE_0RC1LE_0LD0RF_0LE1RG_1RF1LD_0RA1LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17036_09 : ~halts (TM_from_str "1RB1RE_0RC1LE_0LD1RA_0RE0LD_1LF0RG_0LA1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17036_10 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD---_1LA1RE_0RG0LF_1RC1LA_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17036_11 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0LC_0LE0RG_1LF0RC_1RD1LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17036_12 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0LE_0LE0RG_1LF0RC_1RD1LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17036_13 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0LE_1LA0RG_1LF0RC_1RD1LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17036_14 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0LG_1LA1RF_---0LF_1RC0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
