(* SBC7_16934.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16934) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16934_00 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RF_1RC0LC_---0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16934_01 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RF_1RC0LC_---0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16934_02 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RF_1RC0LC_0RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_16934_03 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RF_1RC0LC_0RB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1;0;1;0] [1] [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16934_04 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RF_1RC0LC_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16934_05 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RA1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16934_06 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RG_1RC0LF_0RA1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16934_07 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RG_1RC1RF_0LD---_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16934_08 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE1RG_1RF0LC_0RA0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16934_09 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_1RC0LE_0RF0LC_0LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16934_10 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_1RC0LE_0RF0LC_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16934_11 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_1RC0LE_0RF0RG_0LD0RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16934_12 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RD1LB_0RA0LE_0RF0LG_1RA0RD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_16934_13 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RF1LD_1RD0LE_0RA0RF_1LB0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [1] [0] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16934_14 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RG1LD_0LE---_0RF0LG_0LC0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
