(* SBC7_1742.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1742) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_1742_00 : ~halts (TM_from_str "1RB0LC_0LA0LE_1LD1LD_1RE1LB_1LA1RF_0RD0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_1RD1RD_1LE1RB_1RA1LF_0LD0LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1742_01 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD0RA_1LB0RA_1LC1RF_0RG---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1742_02 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LB_0RE---_0RF0RD_1RG1RC_0LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1742_03 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LB_0RE---_0RF0RD_1RG1RC_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1742_04 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LB_0RE---_0RF0RD_1RG1RC_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1742_05 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LB_0RE---_0RF1LG_1RA1RC_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1742_06 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LB_0RE0RD_0RF1LG_1RA1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1742_07 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LB_0RE0RD_0RF1LG_1RA1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101100 d1a=1011 *)
Lemma sbc7_1742_08 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LB_1RA0RD_1RF0RE_1RG---_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1742_09 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LB_1RE0RD_0RF1LG_1RA1RC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_1742_10 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LB_1RE0RD_0RF1LG_1RA1RC_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1742_11 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LG_0RE---_0RF0RD_1LB1RC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1742_12 : ~halts (TM_from_str "1RB0LC_0LA0LF_0RD1LB_1LE1RE_0RF0LC_1RC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RF_0LD1RB_1RE1LE_0LF0RC_1LC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1742_13 : ~halts (TM_from_str "1RB0LC_0LA0LF_0RD1LB_1LE1RE_0RF1RB_1RC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RF_0LD1RB_1RE1LE_0LF1LB_1LC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1742_14 : ~halts (TM_from_str "1RB0LC_0LA0LF_0RD1LF_1LC0RE_1RD1RE_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RF_0LD1RF_1RC0LE_1LD1LE_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
