(* SBC7_18189.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18189) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18189_00 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1LD_0LB0LD_0RD0RA_0RC0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18189_01 : ~halts (TM_from_str "1RB---_1LC0LG_0RE0LD_1RE0LD_0RF1LG_0LB1RA_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18189_02 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_---0RE_1RF0LG_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18189_03 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF0LD_0RD0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18189_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF0LD_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18189_05 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF0LG_0RD0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18189_06 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF1LA_0RD0RF_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18189_07 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LC0RE_1RF1RC_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18189_08 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1LA0RE_1RF0LD_0RD0RF_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18189_09 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1LA0RE_1RF0LD_0RD0RF_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18189_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1LA0RE_1RF0LG_0RD0RF_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18189_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE0RD_1RF0RB_0RA0LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18189_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE0RD_1RF0RB_1RA0LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_18189_13 : ~halts (TM_from_str "1RB---_1LC0RA_1RB1RD_1LG0LE_1LF1RF_1RG0LD_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18189_14 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1LE1LC_1RB0LD_1RA1RG_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
