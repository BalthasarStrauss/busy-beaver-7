(* SBC7_18874.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18874) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1LD_0LE1LD_1RE1RF_0RG0RA_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18874_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1LD_0LE1LD_1RE1RF_1RG0RA_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1LD_0LE1LD_1RE1RF_1RG0RA_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_03 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1LD_0LE1LD_1RE1RF_1RG0RA_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1LD_0LE1LD_1RE1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_05 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1LD_0LE1LD_1RE1RF_1RG0RA_1LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_06 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1LD_0LE1LD_1RE1RF_1RG0RA_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RA1RF_0RG0RA_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_08 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RA1RF_1RG0RA_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RE1RF_0RG0RA_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_10 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RE1RF_0RG0RA_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_11 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RE1RF_0RG0RA_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_12 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RE1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18874_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RE1RF_1RG0RA_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18874_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RA_1LE0LA_1RC1RG_0RC1RE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.
