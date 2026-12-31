(* SBC7_16926.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16926) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_16926_00 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LE1LD_1LB1RB_1RF0RC_0RA0RF_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;1;1;0;0] [1;1;1;0;0] [0;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16926_01 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LF0LD_0RE---_1LC0RA_1RE1LB_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1RF0RD_0LE---_1RC0LA_1LE1RB_1RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16926_02 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_0RA---_0RF0LB_1RC0RD_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16926_03 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_0RA---_0RF0LB_1RC0RG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16926_04 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_0RA---_1LA0RF_1RC0RD_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16926_05 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_0RA0LD_1LA0RF_1RC0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16926_06 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB0LF_0RA1LD_0RE---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB0RF_0LA1RD_0LE---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16926_07 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB0LF_0RA1RB_0RE---_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB0RF_0LA1LB_0LE---_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16926_08 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB0RA_0RA1RF_0LC---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB0LA_0LA1LF_0RC---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16926_09 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB1LE_0RA1LF_---0RD_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB1RE_0LA1RF_---0LD_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16926_10 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LE0RA_0RF1LB_1RB0LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RE0LA_0LF1RB_1LB0RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_16926_11 : ~halts (TM_from_str "1RB1RE_0LC0RA_1RD0RC_0LE0RB_0LG0RF_1LD---_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100101 d1=001001 d1a=- *)
Lemma sbc7_16926_12 : ~halts (TM_from_str "1RB1RE_0LC0RA_1RD0RC_1LA0RD_1LF0LE_0LD1LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D A [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16926_13 : ~halts (TM_from_str "1RB1RE_0LC0RB_0RE0LD_1LA---_1RF1LG_1LC0RE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LB_0LE0RD_1RA---_1LF1RG_1RC0LE_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16926_14 : ~halts (TM_from_str "1RB1RE_0LC0RB_0RE0LD_1LE---_1RF0LB_1LC1RG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LB_0LE0RD_1RE---_1LF0RB_1RC1LG_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
