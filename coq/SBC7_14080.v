(* SBC7_14080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14080_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RB_1RE0LE_1LA0RF_0LD---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14080_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RB_1RE0LE_1LA1RF_1LA---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14080_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RB_1RE0LE_1LA1RF_1LD---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14080_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RB_1RE0LF_1LA1RF_1LA---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14080_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0LF_0LF1RC_1LA1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14080_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_0LF1LA_0RC0LB_1RA0RC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14080_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_0LF1LA_1RD0LB_1RA0RC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14080_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LE_1RF0LC_1LD0RC_0RC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14080_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LE_1RF0LC_1LD0RC_1LG0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14080_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LE_1RF0LC_1LD0RE_0RC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14080_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LF_1RA0LA_1RC1LF_0RA0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14080_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_---0LE_1LF1RC_1RC1RA_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14080_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_---0LE_1LF1RC_1RG1RA_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14080_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_---0LE_1LF1RC_1RG1RD_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14080_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_0LC0LA_1LF1RC_1RF1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
