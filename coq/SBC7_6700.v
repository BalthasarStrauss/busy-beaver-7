(* SBC7_6700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6700_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1LE0LB_0LF0LA_1LA0RG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_---0RD_1RE0RB_0RF0RA_1RA0LG_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6700_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1LE0LB_0LF0LA_1RE0RG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_---0RD_1RE0RB_0RF0RA_1LE0LG_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6700_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1LE0LB_1LF0LA_1RA1RE_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_---0RD_1RE0RB_1RF0RA_1LA1LE_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6700_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1LE0LB_1LF0LA_1RE1RE_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_---0RD_1RE0RB_1RF0RA_1LE1LE_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_6700_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1RA1LE_0LF1LF_0RG1RF_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_6700_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1RA1LE_1LF0LB_0RC1RA_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6700_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1RA1LE_1LF0LB_0RC1RG_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6700_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1RE1LG_0LF0RA_0RC1RA_1LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6700_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_---1RD_1LE1LE_1RA0LF_0LD0RD_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6700_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD0LC_1RE1RB_0RF0RF_1RA0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6700_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD1LC_1LE1RF_1LA0LE_0LF0RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_0RD1RC_1RE1LF_1RA0RE_0RF0LA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6700_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD1RD_1RF1LE_1RA0LC_0LD0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6700_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD1RD_1RF1LE_1RA0LC_0LD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6700_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA0LB_1LF---_1RB0LE_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6700_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA0LB_1LF---_1RB0LE_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
