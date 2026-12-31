(* SBC7_19261.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19261) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19261_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC0LD_0LF0RE_1RA0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19261_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC0LD_0LF1RA_1RA0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19261_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC0LD_0LF1RC_1RA0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19261_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC0LD_1LF1RA_---0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19261_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC0LD_1LF1RA_0RE0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19261_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC0LD_1LF1RA_1LG0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19261_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RC0LD_1LE1RE_0RF0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19261_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LD_1LB1LE_0RA0LF_1RG1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19261_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LE0RB_0RF0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19261_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LE1RE_0RF0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19261_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF0LD_1LA1LC_0RF0LD_1RB1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19261_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF0LD_1LA1LC_0RF1LA_1RB1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19261_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF0LD_1LA1RD_0RF0LD_1RB1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_19261_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF0LD_1LA1RD_0RF1LA_1RB1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19261_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF0LD_1LE0RB_0RF0LB_0RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
