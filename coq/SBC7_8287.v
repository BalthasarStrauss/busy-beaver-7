(* SBC7_8287.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8287) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_8287_00 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LC_1LE0RF_0LF0LC_0LA0LG_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RC_1RE0LF_0RF0RC_0RA0RG_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_8287_01 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LC_1LE0RF_0LF0LC_0LA0LG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RC_1RE0LF_0RF0RC_0RA0RG_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_8287_02 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LC_1LE0RG_0LF0LC_0LA0LA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RC_1RE0LG_0RF0RC_0RA0RA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_8287_03 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LC_1LE0RG_0LF0LC_1RE0LA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RC_1RE0LG_0RF0RC_1LE0RA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8287_04 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LE_1LE1LB_0LF0RB_1RC1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RE_1RE1RB_0RF0LB_1LC1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8287_05 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LE_1LE1LB_0LF0RF_1RC1LG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RE_1RE1RB_0RF0LF_1LC1RG_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8287_06 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LE_1LE1LF_0LF0RB_1RC1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RE_1RE1RF_0RF0LB_1LC1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8287_07 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LE_1LE1RC_0LF0RB_1RC1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RE_1RE1LC_0RF0LB_1LC1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8287_08 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LF_1RE1RG_1LF0LG_0LA0RA_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_8287_09 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LF_1RE1RG_1LF1LF_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_8287_10 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LF_1RE1RG_1LF1RE_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8287_11 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LG_1RE1RF_0LF0LF_0RB1LG_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8287_12 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LG_1RE1RF_1LD0LF_0RB1LG_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8287_13 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RB_1LE1LG_1RF0LA_0RE1RD_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8287_14 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RD_1LE0RF_0LF0LE_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LD_1RE0LF_0RF0RE_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
