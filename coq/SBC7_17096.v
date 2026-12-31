(* SBC7_17096.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17096) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17096_00 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LF_1RA0RA_1RF0RD_0LG0RC_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17096_01 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RC_1RA0LC_1RF1RF_0RD0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17096_02 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RC_1RA0LC_1RF1RF_0RD0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17096_03 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RE_1RA0RA_0RF0RD_1LG0LF_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17096_04 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RE_1RA0RA_1RF0RD_0LF0LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17096_05 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RE_1RA0RA_1RF0RD_0LG0LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17096_06 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RE_1RA0RC_0RF0RD_1LG0LF_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17096_07 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0LF_1RE0LA_1LD0RC_1LG0LD_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17096_08 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1RE_0LA1LD_0RF0RG_1LD0LF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17096_09 : ~halts (TM_from_str "1RB1RE_1RC0LA_0LD---_0RG0LE_0RF1RC_1LC1RD_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17096_10 : ~halts (TM_from_str "1RB1RE_1RC0LA_0LD---_1LA0RE_0RF0LE_1LD1RG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17096_11 : ~halts (TM_from_str "1RB1RE_1RC0LA_0RD---_1LA1RF_1LE0LF_0RG1LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17096_12 : ~halts (TM_from_str "1RB1RE_1RC0LA_0RD0LE_1LA0RE_0RF1RG_1LG1RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17096_13 : ~halts (TM_from_str "1RB1RE_1RC0LA_0RD0LE_1LA0RG_0RF0LE_1LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17096_14 : ~halts (TM_from_str "1RB1RE_1RC0LA_0RD1LA_1LA0RG_0RF0LE_1LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
