(* SBC7_7826.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7826) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7826_00 : ~halts (TM_from_str "1RB1LC_1RC0RA_0LD1RE_1LE1LB_1RA1RF_0RC0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7826_01 : ~halts (TM_from_str "1RB1LC_1RC0RA_0LD1RE_1LE1LB_1RA1RF_0RC1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_7826_02 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD0RB_0LE0RD_1LF0LE_1LG---_1RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD0LB_0RE0LD_1RF0RE_1RG---_1LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7826_03 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD0RB_0RF0LE_1LF0RD_1LB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD0LB_0LF0RE_1RF0LD_1RB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7826_04 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD0LF_1RE0LF_1RF0LA_1LE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_7826_05 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD0LG_1LE0RF_0LF---_1RA0LA_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7826_06 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7826_07 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7826_08 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7826_09 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7826_10 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7826_11 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RB_1RC0LE_1LF0RB_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD0LB_1LC0RE_1RF0LB_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7826_12 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RB_1RC0LE_1LF0RD_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD0LB_1LC0RE_1RF0LD_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7826_13 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RB_1RC0LE_1LF1LC_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD0LB_1LC0RE_1RF1RC_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_7826_14 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RE_0LE0LA_1RA0LF_1LG---_0LG1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.
