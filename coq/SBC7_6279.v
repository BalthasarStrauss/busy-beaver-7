(* SBC7_6279.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6279) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6279_00 : ~halts (TM_from_str "1RB0RF_1LC0RB_0RA0LD_0LE1LG_1LF1LA_0LC0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0LA0RD_0RE1RG_1RF1RA_0RC0LD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6279_01 : ~halts (TM_from_str "1RB0RF_1LC0RB_0RC0RD_1LE0LD_0RF0LF_1LB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6279_02 : ~halts (TM_from_str "1RB0RF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LG1LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RG1RF_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6279_03 : ~halts (TM_from_str "1RB0RF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LG1LF_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RG1RF_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6279_04 : ~halts (TM_from_str "1RB0RF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LG1LF_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RG1RF_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6279_05 : ~halts (TM_from_str "1RB0RF_1LC0RB_0RE0LD_1LA---_1RF1RB_0LG1LF_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0LE0RD_1RA---_1LF1LB_0RG1RF_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6279_06 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RA0LD_0LE1RG_0RB1LF_1LD0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_1LA0RD_0RE1LG_0LB1RF_1RD0LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6279_07 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RA1RD_---0LE_0LG1LF_1LG0RB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_1LA1LD_---0RE_0RG1RF_1RG0LB_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6279_08 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LD1LB_1RE0LG_0RA---_0RD1RG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0RD1RB_1LE0RG_0LA---_0LD1LG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6279_09 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LE0LD_0RE---_1RF1LG_0RB0LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0RE0RD_0LE---_1LF1RG_0LB0RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6279_10 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LE0LD_1LC0RF_1RF1RB_1RG---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_6279_11 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LE0LD_1RE1LG_1RA---_0RD0LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0RE0RD_1LE1RG_1LA---_0LD0RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6279_12 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LE0RD_---1LE_1RA0LG_1LC0RE_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6279_13 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LE1LD_0RB---_1RF1LG_0RB0LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0RE1RD_0LB---_1LF1RG_0LB0RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_6279_14 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA0LD_0LE---_1LF0LB_1RB0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA0RD_0RE---_1RF0RB_1LB0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.
