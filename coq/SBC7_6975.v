(* SBC7_6975.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6975) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6975_00 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD1RE_1LC---_0RG0LA_1RC0LA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6975_01 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD1RG_0RE0RB_1LF---_1RF0LA_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6975_02 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD1RG_1RE0RB_0LA---_1RF0LA_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6975_03 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD1RG_1RE0RB_0LA---_1RF0LA_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6975_04 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD1RG_1RE0RB_0LF---_1RF0LA_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6975_05 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD1RG_1RE0RB_1LD---_1RF0LA_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6975_06 : ~halts (TM_from_str "1RB1LA_0RC1LG_0LC1RD_0RE0RF_1RF0RB_1LA---_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_6975_07 : ~halts (TM_from_str "1RB1LA_0RC1LG_0RD---_1LE0RG_0LF0RF_0LA1LD_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RG_0LD---_1RE0LG_0RF0LF_0RA1RD_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_6975_08 : ~halts (TM_from_str "1RB1LA_0RC1LG_0RD0LD_1LE0RF_0LF0RC_0LA0LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RG_0LD0RD_1RE0LF_0RF0LC_0RA0RB_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6975_09 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1LE_1LC---_0RF0RE_1RA1RG_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6975_10 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1RG_1LE---_0RC1LF_1RC0RE_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6975_11 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LC1LD_0LE0LG_0LF0RF_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_1RC1RD_0RE0RG_0RF0LF_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6975_12 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6975_13 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LC1LD_0LE0LG_1LF0RF_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_1RC1RD_0RE0RG_1RF0LF_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6975_14 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_0LF0LD_0RG1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_0RF0RD_0LG1RF_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
