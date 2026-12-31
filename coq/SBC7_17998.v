(* SBC7_17998.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17998) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_00 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA0RG_1RF---_1LA1LD_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_01 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1LE_1RD0RF_---0RB_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_02 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1LF_1RD---_0RF0RB_0RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_17998_03 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1LF_1RF---_1RD0RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_04 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RE_0RF---_0LG0RB_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_05 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RE_1LA1LG_0RF---_0LG0RB_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_06 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RF_1LE0RB_1RC0LA_1RG---_1LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_07 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RF_1LE1LG_1LF0LA_1RD---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17998_08 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD1RA_0LG1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_09 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD1RA_0RC1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_10 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0RB_1RF0RG_1LA1LE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_11 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0RG_1RF---_1LA1LD_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_12 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA1LF_1RD---_0RF0RG_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_13 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RF_1LE0RB_1RC0LA_1LA0LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17998_14 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RF_1RE0RB_0LE1LA_0RG---_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
