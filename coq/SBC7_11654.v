(* SBC7_11654.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11654) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11654_00 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LC_0LA---_0LF0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_11654_01 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LD_0LE0RA_0LB0LF_1LG---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1LD0RD_0RE0LA_0RB0RF_1RG---_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11654_02 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LE_0LC---_1LF0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11654_03 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0RE1RA_0LF0RB_0LC---_1LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11654_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0RE1RA_1LF0RB_1LC1LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_11654_05 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_1RE1LC_0LE0RF_1RG---_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_11654_06 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0RG_0LE0LE_1LF1RE_1RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11654_07 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD1LG_0LE1RA_---0LF_1LC0RA_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11654_08 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD1RF_1LD1RA_1LC0LB_0RG1LF_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11654_09 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD1RF_1RE1RA_1LC0LB_0RG1LF_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11654_10 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD1RA_0LA0LG_1RF0LB_1LD---_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11654_11 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LC0LD_1RA1LD_1RF0RA_0LG0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11654_12 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RA_1RE---_0RC1LF_1RC0LG_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11654_13 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1LF_0LA0LF_0LF---_0RG1LD_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11654_14 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RA_0LA---_0LF0RG_0RE1LF_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.
