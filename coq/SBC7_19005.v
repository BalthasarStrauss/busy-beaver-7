(* SBC7_19005.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19005) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19005_00 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD0LG_1LA0LD_0RB1LC_1RA---_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19005_01 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD0LG_1LA1LB_0RB1LC_1RA---_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19005_02 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LD_1LA0LD_0RB1LC_1RA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19005_03 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_0RC0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19005_04 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_0RC0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19005_05 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19005_06 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_1LE0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19005_07 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_1LE0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19005_08 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LG_1RA0LC_1LE1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19005_09 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0RA_1RA0LC_0RG0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19005_10 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0RA_1RA0LC_0RG0RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19005_11 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE1LG_1RA0LC_0RC0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_19005_12 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE1LG_1RA0LC_0RC1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19005_13 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE1RA_1RA0LC_0RG0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19005_14 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE1RA_1RA0LC_0RG0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
