(* SBC7_17162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_00 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE0LB_0LG0RF_---1LD_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE1RG_1RE1RA_0LC0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LC1RA_1LC0RF_0LG0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LC1RA_1LC0RF_1LG0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_---0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_05 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_---0LG_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17162_06 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LC1RF_1LC1RE_1RG0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17162_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LC1RF_1LC1RE_1RG0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LE1RA_1LC1LE_0RG0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LE1RA_1LC1LE_0RG0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_0RF1RD_0LG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_0RF1RG_0LG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_12 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RG_0RF1RD_0LD0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_13 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LE1RA_1LC1RE_0RG0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17162_14 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LE1RA_1LC1RE_1RG0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
