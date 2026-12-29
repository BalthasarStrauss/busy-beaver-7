(* SBC7_3626.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3626) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_3626_00 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RA_1LF1LG_0LA0RA_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_3626_01 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RA_1LF1LG_0LA0RE_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_3626_02 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RA_1LF1LG_0LA1RE_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3626_03 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RG_1LF1LF_0LA0RA_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3626_04 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RG_1LF1LF_0LA0RA_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3626_05 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RG_1LF1LF_0LA1RA_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3626_06 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RG_1LF1LF_0LA1RA_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_3626_07 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RG_1LF1RD_0LA0RA_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3626_08 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RG_1LF1RD_0LA0RA_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3626_09 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RG_1LF1RE_0LA0RA_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3626_10 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RG_1LF1RE_0LA0RA_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3626_11 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RB_1RE1RA_0LF0RG_1RB1LG_0LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3626_12 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RG_1LE0LA_0LF0LF_1LB1LD_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0LG_1RE0RA_0RF0RF_1RB1RD_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3626_13 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LA_0RE1RD_1LE1LF_0LG0LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RA_0LE1LD_1RE1RF_0RG0RA_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3626_14 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LA_1LB1RE_0RG1LF_1RC1RA_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
