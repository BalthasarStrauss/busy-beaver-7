(* SBC7_10058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10058_00 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE1LF_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE1RF_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_10058_01 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LD_0RF0RE_0LC1RD_1LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RD_0LF0LE_0RC1LD_1RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10058_02 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LD_0RF0RE_0LC1RD_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RD_0LF0LE_0RC1LD_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10058_03 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_1LA1LE_0RG0LA_0LB0LE_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_1RA1RE_0LG0RA_0RB0RE_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10058_04 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RF_0LE1LE_0LG0RF_0RG0LC_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10058_05 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE0RG_0LA0LA_0RC1RF_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10058_06 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE0RG_0LA0LA_0RC1RF_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10058_07 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE0RG_0LA0LA_0RC1RF_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10058_08 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE0RG_0LA0LA_0RC1RF_0RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10058_09 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE0RG_0LA0LA_0RC1RF_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10058_10 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE0RG_0LA0LA_0RC1RF_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_10058_11 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE0RG_0LA0LA_0RC1RF_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10058_12 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE0RG_0RG0LA_0RC1RF_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10058_13 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE0RG_1RG0LA_0RC1RF_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10058_14 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RB_1LE0LA_0LA0LA_0RG1RF_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
