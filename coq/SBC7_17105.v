(* SBC7_17105.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17105) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17105_00 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD0RE_---0LE_1LA0LF_1LG1RC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=1 *)
Lemma sbc7_17105_01 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1RB_1LE1RA_0LF1LC_0LA0LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17105_02 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RE_0LA1LD_0RF0RB_0RG0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17105_03 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RF_1LA0RE_0RC0LE_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17105_04 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RF_1LA0RE_0RC0LE_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17105_05 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RF_1LA0RE_0RC0LE_0RD0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17105_06 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RF_1LA0RE_0RC0LE_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17105_07 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RF_1LA0RE_0RC0LE_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17105_08 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RF_1LA0RE_0RC0LE_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17105_09 : ~halts (TM_from_str "1RB1RE_1RC0RC_1RD1RD_1LE0RB_0LG1RF_---0RE_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17105_10 : ~halts (TM_from_str "1RB1RE_1RC0RC_1RD1RE_0LA0RG_0RF0RB_1LD0LF_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17105_11 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_0LG0LF_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17105_12 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_0RG1LF_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17105_13 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_0RG1LF_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17105_14 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_0RG1LF_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
