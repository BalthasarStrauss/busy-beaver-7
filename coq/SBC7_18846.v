(* SBC7_18846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18846_00 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0LG_1RE1RB_1LF---_1RA1RG_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18846_01 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD1LC_0LE1RG_1LF1RB_1RA0LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18846_02 : ~halts (TM_from_str "1RB0RA_1RC0RE_1RD0LG_1RE0LA_1LF---_1RA0LG_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18846_03 : ~halts (TM_from_str "1RB0RA_1RC0RE_1RD1LE_0LE---_0RA0LF_1LG1RF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18846_04 : ~halts (TM_from_str "1RB0RA_1RC0RE_1RD1LE_1LB---_0RA0LF_1LG0RD_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18846_05 : ~halts (TM_from_str "1RB0RA_1RC0RE_1RD1LE_1LB---_0RA0LF_1LG1RF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18846_06 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LE_1LB---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F A [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18846_07 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LE_1LE---_1RF0RG_0RA0LC_1LD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18846_08 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LF_1RE1RB_1LC---_1LG1LC_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18846_09 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LF_1RE1RB_1RF---_1LG1LC_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18846_10 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LG_1LE---_1RF1LE_0RA0LC_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18846_11 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD1LG_1LE---_1RF1LE_0RA0LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18846_12 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC0LD_1LE1RC_1RA1RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18846_13 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1LD_1RA1LE_0RE0LC_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18846_14 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1LD_1RA1LE_1RE0LC_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
