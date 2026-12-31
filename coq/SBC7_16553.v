(* SBC7_16553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16553_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA0LD_1LA0RF_1RD---_0RB0LF_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16553_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA0LD_1LA0RF_1RD---_0RB1LC_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16553_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB0LD_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16553_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB0LD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16553_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB0LF_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16553_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB1LC_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16553_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB1LC_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16553_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB1LG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16553_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RC1LD_1LA---_0RF1RB_0LA1LC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0LC1RD_1RA---_0LF1LB_0RA1RC_0RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16553_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RD0LC_0RB0LF_1RF---_1LA0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16553_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RD0LD_1LA1RF_1RD---_0RC0RB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16553_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RD0LD_1LA1RF_1RD---_0RC0RB_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16553_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RD1LC_0RA0LE_1LF0RD_0LG---_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16553_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RF0LD_1LA0RC_1RD---_0LD0RE_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16553_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RF0LD_1LA0RC_1RD---_1LG0RE_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
