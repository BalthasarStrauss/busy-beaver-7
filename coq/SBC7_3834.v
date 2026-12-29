(* SBC7_3834.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3834) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3834_00 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RA1LD_1LE0RB_1LA1LF_0LG---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_0LA1RD_1RE0LB_1RA1RF_0RG---_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3834_01 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RA1LD_1LE0RB_1LA1LF_0LG---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_0LA1RD_1RE0LB_1RA1RF_0RG---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3834_02 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RA1LD_1LE0RB_1LA1LF_0LG---_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_0LA1RD_1RE0LB_1RA1RF_0RG---_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3834_03 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RF0RD_1RE---_1LA0RE_1RD0LG_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3834_04 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LA1RD_1LE0LG_1LC0RB_1LD---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_1RA1LD_1RE0RG_1RC0LB_1RD---_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3834_05 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LE0RD_1RC---_1RA0LF_1LG0RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_1RE0LD_1LC---_1LA0RF_1RG0LE_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3834_06 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RD0RB_1RE0LE_1LA0RC_---0LG_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3834_07 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RD0RB_1RE0LE_1LA0RC_---0LG_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3834_08 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RD0RB_1RE0LE_1LA0RC_---1LG_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3834_09 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RG1RD_0RE0RG_1LF---_1LA1LF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3834_10 : ~halts (TM_from_str "1RB0LF_0LC1RD_---1RD_0RE0RB_1LE1RA_1LD1LG_0LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3834_11 : ~halts (TM_from_str "1RB0LF_0LC1RD_---1RD_0RE0RB_1LE1RA_1RA1LG_0LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3834_12 : ~halts (TM_from_str "1RB0LF_0LC1RD_---1RD_0RE0RB_1LE1RA_1RB1LG_0LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3834_13 : ~halts (TM_from_str "1RB0LF_0LC1RD_---1RD_0RE0RB_1LE1RA_1RD1LG_0LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3834_14 : ~halts (TM_from_str "1RB0LF_0LC1RD_---1RD_0RE0RB_1LE1RA_1RF1LG_0LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
