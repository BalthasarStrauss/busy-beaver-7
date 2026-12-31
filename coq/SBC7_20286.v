(* SBC7_20286.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20286) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20286_00 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RC_1RC0LC_0RD0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20286_01 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RC_1RC0LC_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20286_02 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RC_1RC0LC_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20286_03 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RG_1RC0LC_0RD0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20286_04 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RG_1RC0LC_0RD0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20286_05 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RG_1RC0LC_0RD0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20286_06 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RG_1RC0LC_0RD0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20286_07 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RG_1RC0LC_0RD1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20286_08 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RG_1RC0LC_0RD1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20286_09 : ~halts (TM_from_str "1RB1RF_0LC1LC_0RA1LD_0LE0RG_1RC0LC_1RC0RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20286_10 : ~halts (TM_from_str "1RB1RF_0LC1LD_---1LD_1RE0LG_1RA1LE_0RG0RA_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20286_11 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LB1LD_1LE0LB_1RA0RB_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20286_12 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LB1LD_1LE0LC_1RA0RB_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20286_13 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LB1LD_1LE0LG_1RA0RB_0RE0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20286_14 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LB1LD_1LE0LG_1RA0RB_0RE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
