(* SBC7_18451.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18451) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18451_00 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RB_1LA1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18451_01 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RB_1LA1RF_1RD1RG_1LA0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18451_02 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RB_1LA1RF_1RD1RG_1LA0RC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18451_03 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RB_1LA1RF_1RD1RG_1LA1LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18451_04 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RC_1LA0LG_1RF0LG_0RB0LB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18451_05 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RC_1LA0LG_1RF0LG_0RB1RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18451_06 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD1RD_1LA0RB_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18451_07 : ~halts (TM_from_str "1RB0LD_0LC1RF_0RD1RD_0RE1LF_1LC1RA_0LA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18451_08 : ~halts (TM_from_str "1RB0LD_0LC1RF_0RD1RD_0RE1LF_1LF1RA_0LA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18451_09 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LF0RD_1RE0RB_1RC0LC_1LA1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18451_10 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LA0RD_1RE1LF_1RC0RE_0RF0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18451_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE1LG_1LE0LA_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18451_12 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE1LG_1LE0LA_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18451_13 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE1LG_1LE0LA_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18451_14 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE1LG_1LE0LF_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
