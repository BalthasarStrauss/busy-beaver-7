(* SBC7_18493.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18493) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_0RE0LD_0LC1LB_1LG---_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18493_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD0RA_1LE1RD_0RD0LF_1RA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD1RA_1RE1LC_0RF1LB_1LC1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1LD_1RE0LF_1LC0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LE0LD_0RF1RC_1LB---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LE0LD_0RF1RC_1LB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18493_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LE0LD_1RF1RC_0RA---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LE0LD_1RF1RC_0RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LE0LD_1RF1RC_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18493_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LE0LD_1RF1RC_0RB---_0LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LE0LD_1RF1RC_1LE---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LE0LD_1RF1RC_1LE0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18493_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0RE0LD_0LF1LB_1LD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
