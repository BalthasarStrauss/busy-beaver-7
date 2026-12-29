(* SBC7_6333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6333_00 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0LD_0LB0LG_1RD0LD_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0RE0RD_0RB0RG_1LD0RD_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6333_01 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0LD_0RC---_1LA1RG_1RE0LB_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_6333_02 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0LD_1LB1LG_0RA---_0RC1RA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0RE0RD_1RB1RG_0LA---_0LC1LA_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6333_03 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0RD_1RA0LC_1LD1LF_0RG---_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6333_04 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0RD_1RA0LC_1LD1RE_0RG---_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_6333_05 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0RD_1RA0LC_1LD1RE_0RG---_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_6333_06 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0RD_1RA0LC_1LD1RE_0RG---_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6333_07 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0RD_1RA0LC_1LD1RE_0RG---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6333_08 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0RD_1RA0LC_1LD1RE_0RG---_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_6333_09 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0RD_1RA0LC_1LD1RE_0RG---_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6333_10 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE1LD_0LC---_1LF0LA_1RG1RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0RE1RD_0RC---_1RF0RA_1LG1LG_0LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100111 d1=100110 d1a=- *)
Lemma sbc7_6333_11 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LG1LD_1LE---_0RA0LC_0LG1RE_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0RG1RD_1RE---_0LA0RC_0RG1LE_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6333_12 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RA1LD_1LE1LG_0LB0LD_1RB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0LA1RD_1RE1RG_0RB0RD_1LB1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6333_13 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RA1LD_1RE---_0LG0LF_0LC1LE_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0LA1RD_1LE---_0RG0RF_0RC1RE_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6333_14 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RB0LD_1LE0LD_1RA0LD_1RG---_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
