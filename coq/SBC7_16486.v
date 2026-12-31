(* SBC7_16486.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16486) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16486_00 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1LF---_0RG0LC_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16486_01 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1RF---_0LG0RD_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16486_02 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1RF---_0LG1LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16486_03 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1RF---_1LA0RD_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16486_04 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1RF---_1LA0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16486_05 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1RF---_1LA1LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16486_06 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1RF---_1LD0RD_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16486_07 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1RF---_1LD1LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16486_08 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1RF---_1LF1LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16486_09 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LD_1LF---_0RF1RC_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16486_10 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LD_1LF---_0RG0LC_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16486_11 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LD_1LF---_0RG0LD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16486_12 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LD_1RF---_1LA0RD_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16486_13 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LD_1RF---_1LA0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16486_14 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LD_1RF---_1LA1LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
