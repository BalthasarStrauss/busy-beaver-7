(* SBC7_13222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13222_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0LF0RF_0LE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13222_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD0RF_0LG---_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13222_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD1RF_1LE0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13222_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RF0LC_0LG1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13222_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1RE_0RA0LA_0RF1RF_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13222_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1RE_0RE0LE_0RF1RF_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13222_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1RE_1LG0LA_0RF0LD_1RA0RB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13222_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LD_0RE---_1RG1LF_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13222_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RE_0RF---_1LE1RG_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13222_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RE_0RF---_1RG1LB_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13222_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RB_0RE1RF_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13222_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RE_0RF---_1LB1RG_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13222_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RE_0RF---_1RG1RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13222_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RE_0RF---_1RG1RG_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13222_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RG_1RF---_0LD0LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
