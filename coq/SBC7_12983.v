(* SBC7_12983.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12983) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_12983_00 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0LD_1LE0LB_1LG1LF_1LB0RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D B [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_01 : ~halts (TM_from_str "1RB0LA_0RC1LE_0LD1RC_1LE1RF_1RD0LA_0RG---_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_02 : ~halts (TM_from_str "1RB0LA_0RC1LE_0LD1RC_1LE1RF_1RD0LA_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_12983_03 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RF0RF_0LG1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F D [0] [0] [1;0;1;0] [0] [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0RB_0RF---_1LG1RC_1RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA1LE_1RD0RF_---0RG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_06 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RE_1LA0LD_0LA0RF_0RD0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12983_07 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RE_1LA0RG_0RF0RD_0LG---_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_08 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RE_1LA0RG_0RF0RD_0RG---_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_09 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RG1RD_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_10 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1RC1LA_0RF0RG_1LA0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_11 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_1RE0RB_0LE1LA_0RD0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_12 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RF_1LE0RB_0RA1RF_0RD0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_13 : ~halts (TM_from_str "1RB0LA_1LB0RC_0RF1LD_0LE0RB_1RC0RG_0LA1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12983_14 : ~halts (TM_from_str "1RB0LA_1LB0RC_0RF1LD_0LE0RB_1RC1RG_0LA1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
