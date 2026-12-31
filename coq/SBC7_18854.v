(* SBC7_18854.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18854) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18854_00 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RF0LD_0RE0LD_1LB1RC_0RE1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18854_01 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RF0LD_0RE0LF_1LB1RC_0RE1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18854_02 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RF0LD_0RE0LG_1LB1RC_0RE1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18854_03 : ~halts (TM_from_str "1RB0RB_0LC1LG_0LF0RD_1RE1LC_1RF0RA_1RC1LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18854_04 : ~halts (TM_from_str "1RB0RB_0LC1RD_---1RD_1RE0RA_1LE0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18854_05 : ~halts (TM_from_str "1RB0RB_0LC1RD_---1RD_1RE0RA_1LE0LF_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18854_06 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18854_07 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18854_08 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18854_09 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18854_10 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_0RE0RF_0LF1LE_1LB1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18854_11 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RC1RD_1RE0RA_1RF0LG_0LE---_0LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18854_12 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RG1RD_1RE0RA_1LE0LF_0LC1LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18854_13 : ~halts (TM_from_str "1RB0RB_0LC1RE_---0LD_1RA1RE_1RF0RA_1LF0LG_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18854_14 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RA1RE_0RF0RA_1RG0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
