(* SBC7_5323.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5323) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5323_00 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LF_0LF1LG_0RA0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RF_0RF1RG_0LA0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5323_01 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LA_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5323_02 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5323_03 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LA_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5323_04 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LE_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5323_05 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RE_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LE_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5323_06 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LG_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5323_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LG_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5323_08 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_1RB0RA_0RE1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_1LB0LA_0LE1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5323_09 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1RC1LE_0LF0LG_0RA0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1LC1RE_0RF0RG_0LA0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5323_10 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1RC1LE_0LF0LG_0RA0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1LC1RE_0RF0RG_0LA0LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5323_11 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0RA_1RE0LE_0RB0LC_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_5323_12 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LE0LD_0RB0LG_1RD0LB_0RE0LB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_5323_13 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LE0LD_0RB0LG_1RD0LB_1LB0RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_5323_14 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LE0LD_1LB1LC_1RA1RE_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
