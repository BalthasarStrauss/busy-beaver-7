(* SBC7_17185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17185_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1LD_0RG1RA_0RC0RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1LD_0RG1RA_0RC0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1LD_1RG1RA_0RC0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_0RG1RA_0RC0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_0RG1RA_0RC0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_0RG1RA_0RC0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_0RG1RA_0RC0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_0RG1RA_0RC0LB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_0RG1RA_0RC0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_0RG1RA_0RC0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_0RG1RA_0RC0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_0RG1RA_0RC0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_1LG1RA_0RC0LB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_1RG1RA_0RC0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17185_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RB_1RG1RA_0RC0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
