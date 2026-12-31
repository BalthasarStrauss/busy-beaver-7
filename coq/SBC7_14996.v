(* SBC7_14996.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14996) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14996_00 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE1RG_1RE1RA_0LG1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14996_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_---0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14996_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_---0RG_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14996_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_---0RG_0LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14996_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_---1LG_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14996_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_---1RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14996_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_---1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14996_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_0RG0LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14996_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_0RG1LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14996_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RF_0LG1RB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14996_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RF_1LG1RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14996_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RF_1LC0RG_1LE1RB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14996_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RF_1LC1RE_0LG1RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14996_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RF_1LC1RE_0RG1RB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14996_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RF_1LC1RE_1LG1RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
