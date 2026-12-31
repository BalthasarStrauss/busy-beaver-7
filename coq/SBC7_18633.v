(* SBC7_18633.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18633) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18633_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RE0LD_1RC0LA_0RG1LF_0RA1RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18633_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RE0LD_1RC0LA_0RG1RA_0RA1RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18633_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1LD_1RE1RA_0RG1LB_1RA0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18633_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1LD_1RE1RA_0RG1LB_1RG0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18633_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1LB1RB_1RG1RC_0RC0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18633_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC0LD_1LE1LC_1RA1RE_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18633_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC0LD_1LE1LC_1RA1RE_1RA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18633_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC0LD_1LE1LC_1RA1RE_1RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18633_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC0LD_1LE1LC_1RA1RE_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18633_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LA_0LB1RB_0RA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18633_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RF1LD_0RA1LD_0LB---_0RA1RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18633_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RF1LD_0RA1LD_0LB---_0RA1RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18633_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RF1LD_0RA1LD_0LB---_0RA1RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18633_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RF1LD_1RA1LC_---0LD_1LC1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18633_14 : ~halts (TM_from_str "1RB0LE_1LC0RG_---0LD_1RE0LA_0RF1LB_1LG1RD_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
