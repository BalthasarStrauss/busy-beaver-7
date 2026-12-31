(* SBC7_14765.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14765) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14765_00 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RF1LD_0RE1RB_0RF0LB_0LB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14765_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD0LC_0RE0RG_1LA0RF_1RA0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14765_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD1RA_1RC0LE_1LD1RE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14765_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB0LD_1LA0LG_1RA1RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14765_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB0LD_1LA1LG_1RA0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14765_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB0RG_1LA0LB_1RA0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14765_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB0RG_1LA0LB_1RA1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14765_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB1LC_1LA0LE_1RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14765_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_1LC1RG_1LF1LC_0RC1LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14765_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RD0LB_0RA1RE_0LF---_0LG0LF_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_14765_10 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RG1LD_1LE0RG_1RB1RE_1RE1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14765_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RG1RA_0LE0LG_0RF1LB_1RC---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14765_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA0RD_0RF0LE_1LC---_1LC1RG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14765_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RA_0LE1LD_0LB0RA_1LE1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LA_0RE1RD_0RB0LA_1RE1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B C [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14765_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RA_0LE1LG_0LB0RA_1LE1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LA_0RE1RG_0RB0LA_1RE1LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B C [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
