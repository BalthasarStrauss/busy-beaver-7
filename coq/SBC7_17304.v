(* SBC7_17304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17304_00 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA1LG_0RA1LF_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA1RG_0LA1RF_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17304_01 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RA0LD_0LE1LC_0RF1RB_1LA---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17304_02 : ~halts (TM_from_str "1RB1RG_1LC0RB_1RC0LD_1LE0RA_1LA0LF_0LA---_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_1LC0RD_1RE0LA_1RA0RF_0RA---_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17304_03 : ~halts (TM_from_str "1RB1RG_1LC0RB_1RC0LD_1LE0RA_1LA0LF_0LA---_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_1LC0RD_1RE0LA_1RA0RF_0RA---_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17304_04 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_0RE---_1RF1LB_0LA0LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0RE0RD_0LE---_1LF1RB_0RA0RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17304_05 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE1LD_1RE---_1RG1LF_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0RE1RD_1LE---_1LG1RF_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17304_06 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LF0RD_0LF0LE_0LD---_1RG1LB_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0RF0LD_0RF0RE_0RD---_1LG1RB_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17304_07 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_0LB0LC_1RG0RF_1LE---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17304_08 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_0LB0LC_1RG1RF_1LD---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17304_09 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_0LB0LC_1RG1RF_1RC---_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17304_10 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_0LB0LD_1RG0RF_1LE---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17304_11 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_1RA1LF_1LC1RD_0LB1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17304_12 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_1RA1LF_1RD1RD_0LB1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17304_13 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_1RA1LF_1RD1RD_0LB1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17304_14 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE1RD_0RE0LC_1LF1RA_0LA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
