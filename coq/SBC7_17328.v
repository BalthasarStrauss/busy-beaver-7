(* SBC7_17328.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17328) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17328_00 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RA0RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17328_01 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LD_1LE1RF_0LB0RC_0RA0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17328_02 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LD_1LE1RF_0LB0RC_0RA0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17328_03 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LD_1LE1RF_0LB0RC_0RA0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17328_04 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LD_1LE1RF_0LB0RC_0RA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17328_05 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LD_1LE1RF_0LB0RC_0RA1RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17328_06 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LD_1LE1RF_0LB0RC_0RA1RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17328_07 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LD_1LE1RF_0LB0RC_1LD0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17328_08 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LE_1LE0LF_0LB0RG_0RA0RF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17328_09 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LE_1LE0LF_0LB0RG_0RA1LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17328_10 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LE_1LE1LF_0LB---_0RA0RF_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17328_11 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LE_1LE1RD_0LB1RF_---0RA_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17328_12 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LE_1LE1RD_0LB1RF_0RA0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17328_13 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LE_1LE1RD_0LB1RF_0RA0RF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17328_14 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LE_1LE1RD_0LB1RF_0RA0RF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
