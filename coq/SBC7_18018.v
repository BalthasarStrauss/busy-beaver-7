(* SBC7_18018.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18018) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18018_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA1RD_1RF1RG_0LE0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18018_01 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0LD_0RC1LC_1RF0RD_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18018_02 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0LD_0RD1LC_1RF0RD_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18018_03 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0LD_1RD1LC_1RF0RD_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18018_04 : ~halts (TM_from_str "1RB0LD_1LC---_1LF0LD_0LE1LC_1RA1RG_1RE0RD_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18018_05 : ~halts (TM_from_str "1RB0LD_1LC---_1LF0LD_0RE1LC_1RA1RG_1RE0RD_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18018_06 : ~halts (TM_from_str "1RB0LD_1LC---_1RA0RD_1RC1RE_0LF0LC_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18018_07 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1RA_0LC1LC_0RF1LA_0RG0RE_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18018_08 : ~halts (TM_from_str "1RB0LD_1LC0LD_1RE0RD_1RG1LB_1LB1RF_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18018_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0LB_1LA0LB_1RF1RG_0RB0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18018_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0LD_1LA0LB_1RF0RG_0RB0RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18018_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RB0LD_1LA0LD_1RF1RG_1RB0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18018_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RD1LC_1RE0RA_1LF0RG_0RD0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18018_13 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RD0RA_1LB1RE_0RA1RF_0RD0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18018_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RC_1LA1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
