(* SBC7_11252.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11252) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11252_00 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1LF_0LE0RG_1RD0LF_1LE1RB_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11252_01 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1LF_0LE1RG_0LF0RC_1RC1LE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_11252_02 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RB_1LE1RA_0LF0RF_0LA0LG_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11252_03 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RB_1LE1RA_0LF0RG_0LA0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11252_04 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RB_1LE1RA_0LF0RG_0LA0RB_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11252_05 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RB_1LE1RA_0LF0RG_0LA0RG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11252_06 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RB_1LE1RG_0LF0RG_0LA0RB_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11252_07 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RG_1LE1RA_0LF0RG_0LA0RB_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11252_08 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0LE_0LE0RF_1LF1RB_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_11252_09 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0LE_0LE0RF_1LF1RB_1RG1LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11252_10 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0LE_0LE0RG_1LG0LF_0RA0RF_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11252_11 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RD_0LE0RB_1RB1LF_1RA0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LD_0RE0LB_1LB1RF_1LA0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1111 *)
Lemma sbc7_11252_12 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RF_1LE0LC_1LF1LD_1RG0LC_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LF_1RE0RC_1RF1RD_1LG0RC_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1111 *)
Lemma sbc7_11252_13 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RF_1LE0LC_1LF1LD_1RG1RE_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LF_1RE0RC_1RF1RD_1LG1LE_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11252_14 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LF_1LE1RG_0LA0RF_0RD0LD_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
