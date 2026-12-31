(* SBC7_16467.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16467) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16467_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RA_0LG0RE_0LA1LE_0RF0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16467_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RA_1LG0RE_0LA1LE_0RF0LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16467_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RD_0LG0RE_0LA1LE_0RF0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16467_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RE_1LE---_0RF0RA_1RA0LG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16467_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RF_0LD1RE_1LA0RG_0LE0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16467_05 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD---_1RE0LE_0LA0RF_1RA1LG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F C [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16467_06 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0LA_0LE0RG_1LF0RC_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=00 d1=01 d1a=11 *)
Lemma sbc7_16467_07 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0RB_1RE0LA_1LD1RG_1LA1LD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [1] [0] [1] [0] [0;0] [0;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16467_08 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RB_1RE0LA_0LD---_1LG0LA_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16467_09 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RB_1RE0LA_0LF---_1LG0LA_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16467_10 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RB_1RE1RE_0LF---_1LG0LA_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16467_11 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LB---_1RE0RD_1LA1RG_0LE0LG_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16467_12 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LB0RF_1LE---_0LA1RB_1LG0RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_0RB0LF_1RE---_0RA1LB_1RG0LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16467_13 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LB1LB_1LE0RE_0LA0RB_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_0RB1RB_1RE0LE_0RA0LB_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16467_14 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB---_0RF0LE_1RF1LE_0LG0RA_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
