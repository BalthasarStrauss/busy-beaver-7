(* SBC7_17221.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17221) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17221_00 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD1RF_0LA0RE_---1LC_0RG0RB_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17221_01 : ~halts (TM_from_str "1RB1RF_1RC0RC_1RD1RD_0RE0RB_1RF0LG_1LE---_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17221_02 : ~halts (TM_from_str "1RB1RF_1RC0RC_1RD1RD_0RE0RB_1RF0LG_1LE---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17221_03 : ~halts (TM_from_str "1RB1RF_1RC0RC_1RD1RF_0LE---_0LA1LE_0RG0RB_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17221_04 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LB---_1LE1RG_1LA0RF_0RD0LF_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17221_05 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD---_0RE1RE_1LF0RA_1RE0LG_1LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17221_06 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD---_0RE1RE_1LF0RA_1RE0LG_1LF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17221_07 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD---_0RG1RE_1LF1LE_1RG0LE_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17221_08 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD0RF_0RB1RE_1LF---_1LA0LG_0LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17221_09 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD---_1LE1RF_1LA0RC_0RE0LG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17221_10 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD---_1LE1RG_1LA0RC_0RD0LF_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17221_11 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD---_1LE1RG_1LA0RC_0RD0LF_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17221_12 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD---_1LE1RG_1LA0RC_0RD0LF_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17221_13 : ~halts (TM_from_str "1RB1RF_1RC0RD_0RD0LC_1LE1RF_1LA0RG_0RE0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17221_14 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB0RA_0RC1LE_0RE1LF_0LG---_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
