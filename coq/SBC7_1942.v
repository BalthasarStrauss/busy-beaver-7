(* SBC7_1942.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1942) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1942_00 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_1LE1RF_1LF---_1RA0LD_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1942_01 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_1LE1RF_1LF---_1RA0RB_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1942_02 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_1LE1RF_1LF0RB_1RA---_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1942_03 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_1LE1RF_1LF0RB_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1942_04 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LC_1LE1RA_0LF0RB_0LA0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1942_05 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LC_1LE1RA_0LF0RB_0LA1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1942_06 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD1RF_1LE1RA_0LF0RB_0LA0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1942_07 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD1RF_1LE1RA_0LF0RB_0LA1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1942_08 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD---_0LE1LD_1RE1RF_0RA0RG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1942_09 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RA_0LE---_1LA0LF_1LE0RB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LA_0RE---_1RA0RF_1RE0LB_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1942_10 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RA_0LE---_1LF0LC_1RC0LE_1RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1942_11 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RA_0LE---_1RE0LF_1RG0LC_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LA_0RE---_1LE0RF_1LG0RC_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1942_12 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RA_0LE---_1RE0LF_1RG1RA_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LA_0RE---_1LE0RF_1LG1LA_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1942_13 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RA_0LE---_1RF0LF_1RG---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LA_0RE---_1LF0RF_1LG---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1942_14 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RA_0LE---_1RF1LE_1RG0LB_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LA_0RE---_1LF1RE_1LG0RB_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.
