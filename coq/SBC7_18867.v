(* SBC7_18867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18867_00 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD---_1RE0RA_0LF0LF_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_01 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD---_1RD1RE_1RF0RA_0LF0LG_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18867_02 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD0RG_1RD0LE_0RF1LF_1RC0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_03 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD---_0LE1LD_1RA1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_04 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD---_0LE1LD_1RE1RF_0RG0RA_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_05 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD---_0LE1LD_1RE1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_06 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD0LG_0LE1LD_1RE1RF_1RC0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18867_07 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD0LG_0LE1LD_1RE1RF_1RC0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_08 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD0LG_0LE1LD_1RE1RF_1RC0RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_09 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD0LG_0LE1LD_1RE1RF_1RC0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_10 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD0LG_0LE1LD_1RE1RF_1RC0RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_11 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD---_0LE1LD_1RA1RF_0RG0RA_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18867_12 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD---_0LE1LD_1RA1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_13 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD---_0LE1LD_1RE1RF_0RG0RA_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18867_14 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD---_0LE1LD_1RE1RF_0RG0RA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
