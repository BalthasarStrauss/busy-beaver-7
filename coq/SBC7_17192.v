(* SBC7_17192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17192_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1LA1LD_0RE1RF_1LG0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17192_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1RD_1LA1LD_0RA1LE_1LG0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17192_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1RD_1LA1LD_0RA1RF_1LG0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17192_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1LE0LF_1RA0RG_0RC0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17192_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1RE0LG_1RA0LB_0RC---_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17192_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1RE0LG_1RA0LF_0RC---_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17192_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1RE0LG_1RA0LG_0RC---_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17192_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1RE0LG_1RA0LG_0RC---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17192_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1RE0LG_1RA1RA_0RC---_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17192_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LF0LD_0RA0RD_0LC---_1RG1LC_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17192_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LF0LD_0RA1LD_0LC---_1RD0RG_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17192_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LF0LD_0RA1LG_0LC---_1RD1LC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17192_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LF0LD_0RA1RB_0LC0RG_1RD1LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17192_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LF0LD_0RA1RC_0LC---_1RG1LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17192_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_0RE0LB_1RA1LG_0LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
