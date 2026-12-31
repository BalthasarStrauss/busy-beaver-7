(* SBC7_18135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_18135_00 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LD0RA_1LE1RG_0RB0RA_1RC0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G A [1] [1] [0;0;1] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18135_01 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE0RD_0RF0LE_1LA1RD_1RA1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18135_02 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RD0RD_1RE0LE_1LA1RF_0RG---_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=100110 d1a=11 *)
Lemma sbc7_18135_03 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LE1LA_0RE0LD_1RF0RA_1RB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18135_04 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LE1LD_0RA0LB_0RF0RG_0LD0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18135_05 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LE1LD_0RA1LD_0RF0RG_0LD0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18135_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LE1RD_0RA1LD_0RF0RG_0LD0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18135_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_0LB0LB_0RA0RF_1RG---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18135_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LC1RA_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18135_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LD1RA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18135_10 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0RF_1RC1LE_0LA0RD_1RG1RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18135_11 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0LF_1LE1RG_1LC1RE_0RB0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18135_12 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LA---_1LE0LB_1RF0RB_1LD1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18135_13 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LB---_1LE0LB_1RF0RB_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18135_14 : ~halts (TM_from_str "1RB0LB_1RC1LF_0LD0RE_0LE1LD_1RA1RG_---1RE_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
