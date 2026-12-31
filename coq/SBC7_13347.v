(* SBC7_13347.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13347) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13347_00 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1RF_0LA0RE_---1LB_1LG1RD_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13347_01 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1RF_0LA1RE_---1RF_1LG1RD_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=111010 d1=111111 d1a=- *)
Lemma sbc7_13347_02 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RG_1LE1RA_0RA0LF_---0LG_1LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13347_03 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD1LD_1LE0LB_1LF0RC_1LA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD1RD_1RE0RB_1RF0LC_1RA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [1;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13347_04 : ~halts (TM_from_str "1RB0LB_1RC0RB_0LC1RD_0RE0RA_1LD0LF_1LG---_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13347_05 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD0LF_1LE0RD_0LA0RG_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13347_06 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD1LF_1LE0RD_0LA0RF_---0RG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13347_07 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD1RG_---1LE_0LF1LE_1RF1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13347_08 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD1RG_0LE1LD_1RF1RG_1RE---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13347_09 : ~halts (TM_from_str "1RB0LB_1RC0RD_0LD0LF_0LE0RE_1LF---_0LA0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13347_10 : ~halts (TM_from_str "1RB0LB_1RC0RD_0LD0RB_0RG1LE_1LG0LF_0LE---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LD_0RD0LB_0LG1RE_1RG0RF_0RE---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13347_11 : ~halts (TM_from_str "1RB0LB_1RC0RD_0LD0RG_1RB0LE_1LA1RF_1LG---_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LD_0RD0LG_1LB0RE_1RA1LF_1RG---_0RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13347_12 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LA0RG_1LE1RF_0LF---_0RC0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13347_13 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LB1RE_0LG1LC_1RF0RC_0RG0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13347_14 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LB1RE_0LG1LC_1RF0RC_1RG0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
