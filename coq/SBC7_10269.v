(* SBC7_10269.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10269) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10269_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RE_0LE0LD_1RF1LA_0LE0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LE_0RE0RD_1LF1RA_0RE0RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_10269_01 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RE_0LE0LF_1RF1LA_0LE0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LE_0RE0RF_1LF1RA_0RE0RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10269_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RE_0RC---_1RF1RA_0LA0LG_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10269_03 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RF_0LE---_1LG0LF_1LA0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10269_04 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RF_0LE---_1LG1LB_1LA0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10269_05 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RF_0LE---_1RG0LF_1LA0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10269_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RF_0LE---_1RG0LF_1LA0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10269_07 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RF_0LE---_1RG1LB_1LA0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10269_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RF_0LE---_1RG1LF_1LA0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10269_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RF_0LE---_1RG1LF_1LA0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10269_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RF_1RE---_1RG1LC_1RB0LD_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10269_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RA_0LE---_1LG0LF_0LB1LD_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_10269_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RA_0LE---_1RG0LF_0LB1LD_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10269_13 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RA_0RD1RE_0RF0LA_0LC---_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10269_14 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RA_0RD1RE_0RF0LA_0LG---_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
