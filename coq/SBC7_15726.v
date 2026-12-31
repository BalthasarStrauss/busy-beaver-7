(* SBC7_15726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15726_00 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LF_0RC---_0RG1LF_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15726_01 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LF_0RC---_0RG1LF_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15726_02 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LF_0RC---_0RG1LF_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15726_03 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LF_0RC---_0RG1RC_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15726_04 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LF_0RC---_0RG1RD_1RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15726_05 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LF_0RC1LG_1RF0LE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15726_06 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LG_0RF---_1RD1LB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15726_07 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LG_0RF---_1RD1LB_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15726_08 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LG_0RF---_1RD1LB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15726_09 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LG_0RF---_1RD1RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15726_10 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LG_0RF---_1RD1RA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15726_11 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0RF_0RC---_0LG0LF_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15726_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0RF_0RC1RF_0RC0LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15726_13 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0RF_1LC---_0LC0RG_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15726_14 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0RG_0RF---_0LD1LB_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
