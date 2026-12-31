(* SBC7_19129.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19129) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19129_00 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LE_1LC0LB_0RA---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19129_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LE_1LC0LB_0RA---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19129_02 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LE_1LC0LB_0RA---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19129_03 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LE_1LC0LE_0RA---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19129_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LE_1LC0LE_0RA---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19129_05 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LE_1LC0LE_0RA---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19129_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE1RD_1LC0LB_0RA---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19129_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE1RD_1LC0LB_0RA---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19129_08 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE1RD_1LC0LB_0RA---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19129_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE1RD_1LC0LE_0RA---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19129_10 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE1RD_1LC0LE_0RA---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19129_11 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE1RD_1LC0LE_0RA---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19129_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_1LE0LB_0LB0RA_1RB---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19129_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA1LD_0LE0RF_0RB0LC_1LD1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19129_14 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA1LD_0RE1LD_0RC0LB_0LC---_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
