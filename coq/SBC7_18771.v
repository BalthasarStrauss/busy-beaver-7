(* SBC7_18771.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18771) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18771_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LB0LD_1LE---_1LA0LC_1RA1RG_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18771_01 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_1LE---_1LG0LF_1LE0RC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0LA_1RE---_1RG0RF_1RE0LC_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18771_02 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RA_0LE0LG_1RF1LC_1RC---_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18771_03 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RA_0LE0LG_1RF1LC_1RC---_0RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18771_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RA_0LE0LG_1RF1LC_1RC---_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18771_05 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RA_0LE0RC_1LA1LC_1RC---_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_18771_06 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RA_0LE0RC_1LA1LC_1RC---_0RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18771_07 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RA_0LE0RC_1LA1LC_1RC---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18771_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RE_0LE1RA_1RB0LB_0LC---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_18771_09 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD---_1LE1RG_1LF0LD_0LB1RF_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18771_10 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_0LC1RA_1LC1RE_0LG0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18771_11 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_0LE1RA_1LC1RE_1RB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18771_12 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1RB0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18771_13 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1RB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18771_14 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_1LC1RA_1LC1RE_1RB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
