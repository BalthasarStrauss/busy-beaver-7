(* SBC7_10076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10076_00 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD1RG_0LE---_1RA1LE_0LE0RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_10076_01 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD1LF_0LE1LD_1RB0LB_0LG0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD1RF_0RE1RD_1LB0RB_0RG0LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=011011 d1a=011 *)
Lemma sbc7_10076_02 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RD_---0LE_0LG0RF_1LE1RB_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0LD_---0RE_0RG0LF_1RE1LB_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100111 d1a=1 *)
Lemma sbc7_10076_03 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RG_1RF0LE_---0LD_0LA0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10076_04 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0LA_1LE0RD_0RB1LE_0RC0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_10076_05 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0LF_0LE1RA_1LG1LA_---0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0RF_0RE1LA_1RG1RA_---0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_10076_06 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0LF_0LE1RG_1LG1LA_---0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0RF_0RE1LG_1RG1RA_---0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10076_07 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RF_1LE0RG_---0LA_0LC1RC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10076_08 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RF_1LE0RG_0LA0LA_1LE1RC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10076_09 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RF_1LE0RG_0RB0LA_0LC0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10076_10 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RF_1LE0RG_1RB0LA_1LE1RC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10076_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RA_0RB1RE_1LE0LA_0RF0LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1011 *)
Lemma sbc7_10076_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RA_0RG1RE_1LE0LA_0RF0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10076_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LE1RD_0RD0LA_0RF0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_10076_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LE1RD_1RB0LA_0RF0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.
