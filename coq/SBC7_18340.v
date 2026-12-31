(* SBC7_18340.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18340) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18340_00 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LD_0RE1LF_1LF1RG_0LC0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18340_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LF_1LD0LE_1RF0RB_0RG0RF_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18340_02 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LF_1LD0LE_1RF1RB_0RG0RF_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18340_03 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LG_1LE1RF_0LA0LF_1RG0RB_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18340_04 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LG_1LE1RF_0LA0LF_1RG1RB_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18340_05 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LG_1RE0RD_0RF1LD_1LB1RC_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18340_06 : ~halts (TM_from_str "1RB0LC_0LA0LD_1RD1LF_1RE0RD_1LA0RC_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18340_07 : ~halts (TM_from_str "1RB0LC_0LA0LD_1RD1LF_1RE0RG_1LA0RC_0RF0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18340_08 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD0LF_1LB1RE_1RF0RG_0RD0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18340_09 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD0LF_1LB1RE_1RF1RG_0RD0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_18340_10 : ~halts (TM_from_str "1RB0LC_0LA0LF_0RD0RG_1RE1RC_1LB1LC_1RD---_0LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C E [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18340_11 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD0LD_0RE1RA_1RF---_1LB0RA_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_18340_12 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD0LE_1RE---_0RF1LB_1LB1RC_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [1;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18340_13 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18340_14 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD1LE_1LE1RF_0LF0RB_1RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
