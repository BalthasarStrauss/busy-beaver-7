(* SBC7_14926.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14926) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14926_00 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RF1LD_0RE1RA_0RF0LB_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14926_01 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RF1LD_0RE1RA_0RF0LE_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14926_02 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RG1LD_1RE0LF_0LA1RC_0RC1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14926_03 : ~halts (TM_from_str "1RB0RE_1LC1LE_---1LD_1LE0RA_1RF0LG_0LD1RF_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_---1RD_1RE0LA_1LF0RG_0RD1LF_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14926_04 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LD0LD_1RA1LF_0LD0RA_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0RD0RD_1LA1RF_0RD0LA_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14926_05 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LD0LD_1RA1LF_0LD0RA_0LG---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0RD0RD_1LA1RF_0RD0LA_0RG---_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14926_06 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RF1LD_1LE---_0LB0LG_1LA0RA_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LF1RD_1RE---_0RB0RG_1RA0LA_1LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14926_07 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RF1LD_1LE---_0LB0LG_1LB0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LF1RD_1RE---_0RB0RG_1RB0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14926_08 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RF1LD_1LE---_0LB1LG_1LB0RA_1RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LF1RD_1RE---_0RB1RG_1RB0LA_1LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14926_09 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RF1LD_1LE1LC_0LB0LG_1LG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LF1RD_1RE1RC_0RB0RG_1RG0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14926_10 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RF1LD_1LE1LD_0LB0LG_1LG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LF1RD_1RE1RD_0RB0RG_1RG0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14926_11 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RF1RD_1LE1LD_0LB0LG_0LA0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LF1LD_1RE1RD_0RB0RG_0RA0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14926_12 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RG0LD_1RA---_0LB0LF_1RC1RG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LG0RD_1LA---_0RB0RF_1LC1LG_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14926_13 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD0LC_1RE0LF_0LC0RA_1LG---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD0RC_1LE0RF_0RC0LA_1RG---_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14926_14 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RC1LD_1LE0RF_0LB1LG_1LB0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1LC1RD_1RE0LF_0RB1RG_1RB0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.
