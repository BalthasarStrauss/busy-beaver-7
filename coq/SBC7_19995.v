(* SBC7_19995.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19995) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_19995_00 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD1LD_1RF1LE_0LA0LC_0LC0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD1RD_1LF1RE_0RA0RC_0RC0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19995_01 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RF_0RE0LE_1LG1LA_0RB0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19995_02 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RF_1RB0LE_1LG1LA_0RB0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19995_03 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RF_1LE0LD_0LA0RE_1LD0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LF_1RE0RD_0RA0LE_1RD0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19995_04 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RF_1LE0LD_0LA0RE_1LD0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LF_1RE0RD_0RA0LE_1RD0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19995_05 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RF_1LE0LD_0LA0RE_1LD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LF_1RE0RD_0RA0LE_1RD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19995_06 : ~halts (TM_from_str "1RB1LG_1RC1RC_1RD1RG_0RE0RG_1LF0RC_0RA0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19995_07 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LB0RD_1LE0LC_1LF0LE_0LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_0RB0LD_1RE0RC_1RF0RE_0RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19995_08 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LB0RD_1LE0LD_1LF0LE_0LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_0RB0LD_1RE0RD_1RF0RE_0RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19995_09 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LB0RD_1LE0LG_1LF0LE_0LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_0RB0LD_1RE0RG_1RF0RE_0RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19995_10 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD---_1RF1RE_0RA0LF_1LA0RD_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19995_11 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD0RD_0RE0LD_1RF1RA_0LA0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19995_12 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD0RD_0RE0LD_1RF1RA_0LA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19995_13 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_0LG0LB_0LF---_1LD0LF_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19995_14 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_0LG0LE_1LD0LF_1LD---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
