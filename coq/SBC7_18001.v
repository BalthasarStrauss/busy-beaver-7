(* SBC7_18001.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18001) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18001_00 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1LB0RF_0LA1RA_0RG0RG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18001_01 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1LB0RF_0LA1RA_0RG1RA_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18001_02 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1RA_1LC0RE_1RF0RG_1LG---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18001_03 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1RE_1LB1RF_0LA1RB_0RG---_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18001_04 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_0RF0RD_1LA0RG_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18001_05 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_0RF1RB_0RG0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18001_06 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RC_0LE0LF_0LA1LD_1RG0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D C [0] [1] [1;0;0] [1] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18001_07 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD0RE_0LA0RF_1LA0LC_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18001_08 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD0RE_0LA0RF_1LA0LC_0RC1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18001_09 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD0RG_0RC0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18001_10 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0RE_0LA---_1LA0LC_0LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18001_11 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA---_0RF0LG_0LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18001_12 : ~halts (TM_from_str "1RB0LB_0RC0RF_1RD0LD_1LE0RG_1RF0LD_1RB1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18001_13 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0LE_0RF0RB_1RA0LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18001_14 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0RF_1RD1RB_0RC0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
