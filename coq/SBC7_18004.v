(* SBC7_18004.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18004) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18004_00 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD---_1LE1RG_0RG0LF_0LA0RE_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18004_01 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RG_0LA---_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18004_02 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RG_0LA---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18004_03 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RG_0LA---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18004_04 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RG_0LA---_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18004_05 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD0LF_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18004_06 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE0RG_0LG0LF_1RE0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18004_07 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA---_0RF0LG_0LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18004_08 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD---_1LE1RF_0RF0LE_0LG0RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18004_09 : ~halts (TM_from_str "1RB0LB_1LC---_0LD0LB_1RE0RB_0RF0RG_1RG1LD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18004_10 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_0RG0RD_1LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18004_11 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_1RE1LD_0RG0RF_1RG0LD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18004_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LB_0LA1RE_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18004_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RF0LD_0RE0LF_1RA---_0LG1RD_1LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18004_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1RA1RB_1RF1RB_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
