(* SBC7_4230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4230_00 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD0RA_1LA0LE_---0LD_1RD0LG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD0LA_1RA0RE_---0RD_1LD0RG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4230_01 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD0RA_1LA0LE_---0LD_1RD0LG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD0LA_1RA0RE_---0RD_1LD0RG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4230_02 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD1LE_0LG0LC_0LA1RB_0LC0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD1RE_0RG0RC_0RA1LB_0RC0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4230_03 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD1LG_0LG0LE_---1RF_0LC0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD1RG_0RG0RE_---1LF_0RC0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4230_04 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD---_1RE0RC_1LA0RB_0RG0LB_0LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4230_05 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD---_1RE0RF_1LA0RB_0RG0LB_0LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4230_06 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD0LE_1RE0RC_1LA0RB_1RG0LB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=11 *)
Lemma sbc7_4230_07 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD0LE_1RE0RG_1LA0RB_0RC0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_4230_08 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LC1RD_1RE---_1LA0RB_0LG1LA_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4230_09 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LC1RD_1RE---_1LA0RB_0LG1LA_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_4230_10 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LD0RB_1LE0RE_1RF0LC_1LE0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4230_11 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB1LG_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4230_12 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB1RF_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4230_13 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RB_1LE0RA_0LA0RC_1LE1RC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4230_14 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RB_1LE0RA_0LA0RC_1LE1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
