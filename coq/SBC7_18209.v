(* SBC7_18209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_00 : ~halts (TM_from_str "1RB---_1LC0RG_0RB1LD_0LE1RE_1LF0LE_1RB0RC_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_01 : ~halts (TM_from_str "1RB---_1LC0RG_0RB1LD_0LE1RF_1LF0LE_1RB0RC_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18209_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RG0LD_1LE1LC_1RF1RE_1RB1RA_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18209_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LE0RF_1RF0RC_0RA0LF_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_0LB1RE_0RB1LA_1RC1LE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_0LF1RE_0RB1LA_1RC1LE_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_06 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE0LB_1RF0LD_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE0LB_1RF0LD_0LC0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE0LB_1RF0LD_0LC0RA_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE0LB_1RF0LD_0LC0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE0LD_1RF0LD_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE0LD_1RF0LD_0LC0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18209_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE0LD_1RF0LD_0LC0RA_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18209_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE0LD_1RF0LD_0LC0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18209_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RB0LD_0LE1RB_1RF1LC_1RA0RC_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
