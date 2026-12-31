(* SBC7_9645.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9645) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9645_00 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1RC_1LE0RB_1LB0LA_1RG1RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9645_01 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1RC_1LE0RB_1LB0LA_1RG1RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9645_02 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1RF_0LE---_0LA1LE_0RB0RG_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9645_03 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1RF_0LE---_0LA1LE_0RB0RG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9645_04 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1RG_1LE0LD_0LC1LA_---1RC_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9645_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD0RA_1RE0LF_0LF---_1LB1LC_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9645_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD0RG_1LE0RB_0LF---_1LG0LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9645_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LF_---0LA_0LB1LF_0LA0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RF_---0RA_0RB1RF_0RA0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9645_08 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LF_---0RE_0LB1LF_0LA0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RF_---0LE_0RB1RF_0RA0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9645_09 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LF_0LD0LA_0LB1LB_1RD0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RF_0RD0RA_0RB1RB_1LD0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9645_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LF_1RB0LA_0LB1LB_0LA0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RF_1LB0RA_0RB1RB_0RA0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9645_11 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9645_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9645_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RC0LE_0RF1LE_0LC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_9645_14 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RB_0RA0LC_1LF---_0RB1LA_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
