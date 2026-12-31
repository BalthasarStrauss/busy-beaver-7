(* SBC7_20323.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20323) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20323_00 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0RD_---1RC_0LA1RE_1LA1LB_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0LD_---1LC_0RA1LE_1RA1RB_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20323_01 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0RD_---1RC_0LA1RE_1LB---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0LD_---1LC_0RA1LE_1RB---_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20323_02 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0RD_---1RC_0LA1RE_1LF1LG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0LD_---1LC_0RA1LE_1RF1RG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20323_03 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0RD_---1RC_0LA1RF_1LB1RE_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0LD_---1LC_0RA1LF_1RB1LE_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20323_04 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RA0LD_0LE0LG_0RB---_0RG0LG_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20323_05 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RA0LD_1LE0LG_1RA---_0RG0LG_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20323_06 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE1LD_0LB0LB_0RA0RE_0RD0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20323_07 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF0LD_1LE0LC_1LC1LB_1LF0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF0RD_1RE0RC_1RC1RB_1RF0LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20323_08 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF0LD_1LE0RC_1LC1LB_0LD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF0RD_1RE0LC_1RC1RB_0RD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20323_09 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF0LD_1LE0RC_1LC1LB_1LF0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF0RD_1RE0LC_1RC1RB_1RF0LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20323_10 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF0LD_1LE1RF_1LC1LB_1LF0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF0RD_1RE1LF_1RC1RB_1RF0LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20323_11 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF1LD_0LE0LF_0LC1LB_0RA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF1RD_0RE0RF_0RC1RB_0LA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20323_12 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF1LD_0LE0RA_0LC1LB_0RA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF1RD_0RE0LA_0RC1RB_0LA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20323_13 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF1LD_0LE1RB_0LC1LB_0RA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF1RD_0RE1LB_0RC1RB_0LA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20323_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_---1LD_1RE0LA_0LA0RB_0RG0LD_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.
