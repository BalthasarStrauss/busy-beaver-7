(* SBC7_16485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16485_00 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0LC_1RF---_1LA0RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16485_01 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0LC_1RF---_1LA0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16485_02 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0LC_1RF---_1LC0RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16485_03 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0LC_1RF---_1LC0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16485_04 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0LD_1RF---_1LA0RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16485_05 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0LD_1RF---_1LA0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16485_06 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0LD_1RF---_1LD0RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16485_07 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0LF_1RF---_1LA0RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16485_08 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB0LF_1RF---_1LA0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16485_09 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB1LG_1RF---_1LA0RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16485_10 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB1LG_1RF---_1LD0RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16485_11 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0RB1RB_1RF---_1LC0RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16485_12 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_1RE1LC_1LD0LF_0RA1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0RD_1LE1RC_1RD0RF_0LA1LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16485_13 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1LF---_0RF1RC_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16485_14 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LC_1LF---_0RG---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
