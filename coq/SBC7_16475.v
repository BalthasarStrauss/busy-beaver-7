(* SBC7_16475.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16475) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16475_00 : ~halts (TM_from_str "1RB1LF_1RC1RB_0LD1RE_1RA0LC_1LA0RA_1RF0RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B C [0] [1] [1;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16475_01 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RA_0LA1LE_---1LF_0LC0LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD0LA_0RA1RE_---1RF_0RC0RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16475_02 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LB1RA_1RE1RG_1LF0RB_0LD0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_16475_03 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LD---_0RG0RE_1RF1RB_1LG0RB_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16475_04 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD0LC_1LE1RF_0LB1RC_1RA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16475_05 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD0LD_1LE1RG_0RA0RC_0LB0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16475_06 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD0LF_1LE1RG_0LB0RC_1LE0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16475_07 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1LE_0RC0LD_0LA0RE_1LG---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1RE_0LC0RD_0RA0LE_1RG---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D F [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16475_08 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0LG_1LE0RB_1LC1LA_1RG1LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [1] [1] [1] [0;1;0;1] [0;1;1;1] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16475_09 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LG_1LE0RG_0LA---_0LC1LE_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RG_1RE0LG_0RA---_0RC1RE_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16475_10 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LG_1LE1LB_0LA---_0LC1LB_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RG_1RE1RB_0RA---_0RC1RB_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16475_11 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LG_1LE1RC_0LA---_0LC1LB_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RG_1RE1LC_0RA---_0RC1RB_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16475_12 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD1RE_0LE---_1RF0LA_1LE0LG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16475_13 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0LG_---0LB_0LA0RC_1LE1RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0RG_---0RB_0RA0LC_1RE1LC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16475_14 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RA_0LF0LE_0LG0LC_1RF0RC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
