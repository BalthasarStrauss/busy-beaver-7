(* SBC7_14947.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14947) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14947_00 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD1LF_0LB0LA_0LD---_1RC0RG_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_14947_01 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0RA_1LA---_0LA1LF_1LE0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD0LA_1RA---_0RA1RF_1RE0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [0] [0;1;1] [0] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14947_02 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0RG_1LE0RG_0RD0LB_1LB0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14947_03 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD1RG_1LE0RE_1LF0LD_1LA1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B C [1] [1] [1;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14947_04 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0LG_1LF0LA_0LD---_0LB1LA_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0RG_1RF0RA_0RD---_0RB1RA_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14947_05 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0LG_1LF0LA_0LD---_0LB1LA_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0RG_1RF0RA_0RD---_0RB1RA_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14947_06 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0RC_0RA1LD_1RF0LE_1RB---_1LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14947_07 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD---_1LE1LD_1RF0LB_0RG0RG_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14947_08 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD---_1RG0LE_0RF1RC_1LC1RD_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14947_09 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0LC_0LE---_0LF1RB_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14947_10 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0LC_1LE1RB_1LF0RD_0LG1RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14947_11 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0LF_0LE---_0LF1RB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14947_12 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0LF_0LE---_1LB1RB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14947_13 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0LF_1LE---_0LA1RB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14947_14 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0RD_0LE---_0LF1RB_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
