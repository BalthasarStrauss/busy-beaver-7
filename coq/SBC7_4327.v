(* SBC7_4327.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4327) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4327_00 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RB_1RE1RA_1RF0LG_0LE1LC_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4327_01 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RE_1LE1RG_0LF0RB_0LA0RF_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4327_02 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RE_1LE1RG_0LF0RB_0LA0RF_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4327_03 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RE_1LE1RG_0LF0RB_0LA1RB_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4327_04 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LD1LE_0LA1LE_0RE0LF_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1RD1RE_0RA1RE_0LE0RF_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4327_05 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LD1RE_0LA1LE_1RB0LA_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1RD1LE_0RA1RE_1LB0RA_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4327_06 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LD1RE_0LA1LE_1RB0LF_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1RD1LE_0RA1RE_1LB0RF_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4327_07 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE1RA_0LF---_0LA0RB_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4327_08 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE1RA_0LF---_0LA0RB_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4327_09 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE1RA_0LF---_0LA0RB_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4327_10 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE1RA_0LF0LF_0LA0RB_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4327_11 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE1RA_0LF0LF_0LA0RB_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4327_12 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE1RA_0LF0LF_0LA0RB_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4327_13 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE1RA_0LF0RG_0LA0RB_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4327_14 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE1RA_0LF1LC_0LG0RB_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
