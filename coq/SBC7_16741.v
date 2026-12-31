(* SBC7_16741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_00 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RE_0LA0RE_1RF0LC_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_01 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RE_0LA0RE_1RF0LC_1RA1LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_02 : ~halts (TM_from_str "1RB1RC_0RC1LA_0LD1RF_1LE0LA_1RB0LE_0RG---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_03 : ~halts (TM_from_str "1RB1RC_0RC1LA_0LD1RF_1LE0LE_1RB0LE_0RG---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16741_04 : ~halts (TM_from_str "1RB1RC_0RC1LB_1RD1LE_0LC0RG_1RA0LF_---0LB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_05 : ~halts (TM_from_str "1RB1RC_0RC1LC_0RD0LE_1LA0RF_1RF0RG_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16741_06 : ~halts (TM_from_str "1RB1RC_0RC1LC_0RD0LF_1LE0RG_0LF---_1RG1LA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_07 : ~halts (TM_from_str "1RB1RC_0RC1LC_1LD0RG_1RE1LA_0LC0RF_1RC---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16741_08 : ~halts (TM_from_str "1RB1RC_0RC1LC_1LD0RG_1RE1LA_0LC0RF_1RC---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_09 : ~halts (TM_from_str "1RB1RC_0RC1LD_0LD1RA_1RE0RF_1LE0LA_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_10 : ~halts (TM_from_str "1RB1RC_0RC1LD_0LD1RA_1RE0RG_1LF---_---0LA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_11 : ~halts (TM_from_str "1RB1RC_0RC1LD_0LD1RA_1RE0RG_1LF---_0LD0LA_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_12 : ~halts (TM_from_str "1RB1RC_0RC1LD_0LD1RF_1RE0LA_0LB0RA_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_13 : ~halts (TM_from_str "1RB1RC_0RC1LD_0LD1RF_1RE0LA_0LB0RA_0RG---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16741_14 : ~halts (TM_from_str "1RB1RC_0RC1LD_1LD1RF_0LA0RE_0RC0LC_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
