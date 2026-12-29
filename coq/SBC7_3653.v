(* SBC7_3653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3653_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1LA_1LE0RG_1RC0LF_1LB0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3653_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1LA_1LE0RG_1RC0LF_1LB0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3653_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3653_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3653_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3653_05 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_3653_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3653_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0LD_0LF0RA_0RC0RA_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0RD_0RF0LA_0LC0LA_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3653_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0LE_0LF0LA_0RC0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0RE_0RF0RA_0LC0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3653_09 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0LE_0LF0LC_0RC0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0RE_0RF0RC_0LC0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3653_10 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0LE_1LA0LC_0LF1RG_1RE0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_3653_11 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_---1LE_1LF0RA_0LA0LG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LA_---1RE_1RF0LA_0RA0RG_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_3653_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_---1RA_1LF1RE_1RD0LG_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3653_13 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LF0LA_0RD0RC_0LG---_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3653_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LF0LA_1LD0RC_0LG---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.
