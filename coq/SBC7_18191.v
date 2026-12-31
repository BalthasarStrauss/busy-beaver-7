(* SBC7_18191.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18191) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18191_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LB_1RF1RG_0LG0RA_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18191_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LD_1RF0LD_0LG0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18191_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LD_1RF0LD_1LG0RA_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18191_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0RD_0LE1LD_0LB0LF_1RB0LG_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18191_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_0LE0LB_1RF1RB_0RA1RB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18191_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE0LB_1RF0LD_1RA0RA_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18191_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE0LB_1RF0LD_1RB0RA_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18191_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE0LB_1RF0LD_1RB0RA_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18191_08 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE0LB_1RF0LD_1RB0RF_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18191_09 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE0LD_1RF0LD_1RA0RA_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18191_10 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE0LD_1RF0LD_1RB0RA_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18191_11 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE0LD_1RF0LD_1RB0RA_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18191_12 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE0LD_1RF0LD_1RB0RF_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18191_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1RD_1LF1RE_0RF0LC_1RG0LD_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_18191_14 : ~halts (TM_from_str "1RB---_1LC0RC_1LD1LA_0RE1RF_0RB1RD_0LG0LF_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C D [0] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.
