(* SBC7_20203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20203_00 : ~halts (TM_from_str "1RB1RE_0LC0RE_0RF0RD_1LA---_1LF1RC_0LA0RG_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20203_01 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LD1RC_1RA0LE_0RF0LB_1RG---_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20203_02 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LD1RC_1RA0LE_0RF0LC_0LD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20203_03 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LD1RC_1RA0LE_0RF0LC_0LD1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20203_04 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LD1RC_1RA0LE_1RF0RG_1RB0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_20203_05 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LE0RD_0LE1RG_1RD1LF_0RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D B [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20203_06 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RA0LD_1LC1RD_1RF0RG_0RC0RE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20203_07 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RA0LD_1LC1RD_1RF1RG_0RC0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20203_08 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1LD_0LE0RF_1RC0LC_1RG0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20203_09 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1LD_0LE0RF_1RC0LC_1RG0RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20203_10 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1LD_0LE1LE_1RC0LC_0RG0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20203_11 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1LD_0LE1LE_1RC0LC_0RG0RC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20203_12 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1LD_0LE1LE_1RC0LC_1RG0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20203_13 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1LD_0LE1LE_1RC0LC_1RG0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20203_14 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
