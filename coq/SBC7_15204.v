(* SBC7_15204.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15204) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15204_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LG0LD_1RA0RF_0LE1RD_0LB---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15204_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LG0LD_1RA0RF_1RA---_0LB1RD_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15204_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RA1RD_0LF1LE_0RA0LD_1RC1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15204_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RA1RD_0RB1LE_0RA0LF_0LD1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15204_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RA1RD_1RC1LE_0RA0LF_0LD1LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15204_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RA1RD_1RC1LE_0RA0LF_0LD1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15204_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RA1RD_1RC1LE_0RA0LF_0LD1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15204_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_0LE0LF_1RF0LC_0RA0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15204_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_0LE0LF_1RF0LC_0RA0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15204_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_0LE0LF_1RF0LC_0RA1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15204_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_0LE0LG_1RF0LC_0RA---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15204_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_0LE0LG_1RF0LC_0RA---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_15204_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC0LD_1LF1RF_1RA0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E E [1] [1] [0;0;1] [1] [0;0;1;1;0] [1;0;1;1;0] [0;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15204_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC1RB_1LB1RF_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15204_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC1RB_1RF0LB_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
