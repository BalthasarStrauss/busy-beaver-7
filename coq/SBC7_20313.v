(* SBC7_20313.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20313) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20313_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_1LE0LB_1RA1LG_1LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20313_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_1LE0LF_1RA1LG_1LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20313_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_1LE1LG_1RA0LB_0RB---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20313_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_1RA0LF_1RA1LG_1LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20313_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_1RE0LB_1RA1LG_1LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20313_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG1LD_1LA0RG_1RF1RF_0RB1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20313_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20313_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20313_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0LG---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20313_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_1LD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20313_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_1LF0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20313_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20313_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20313_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_0LG---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20313_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_1LD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
