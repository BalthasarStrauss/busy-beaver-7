(* SBC7_20068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20068) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20068_00 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_1RE0LD_0LB---_0LA0LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LA_1LE0RD_0RB---_0RA0RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20068_01 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_1RE0LD_0LB---_0LA0LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LA_1LE0RD_0RB---_0RA0RG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20068_02 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_1RE0LD_1LB---_0LA0LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LA_1LE0RD_1RB---_0RA0RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20068_03 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_1RE0LD_1LB---_0LA0LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LA_1LE0RD_1RB---_0RA0RG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20068_04 : ~halts (TM_from_str "1RB1RB_1RC1LF_1RD0RC_1LE0RB_1LG0LB_0RF0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20068_05 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD0RA_1LE0LD_0LA0LF_1LC0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RG_1RD0LA_1RE0RD_0RA0RF_1RC0RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_20068_06 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1RF_1LA0LE_1RG1LD_0RB0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_20068_07 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1RF_1LA0LE_1RG1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_20068_08 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1RG_1LA0LE_0LE0RF_0LC---_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_20068_09 : ~halts (TM_from_str "1RB1RB_1RC1RB_1RD1RF_1RE1LG_0LF---_0RB0LD_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20068_10 : ~halts (TM_from_str "1RB1RB_1RC1RC_0RD0RG_1LE0RB_0LF0LD_1RB0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20068_11 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LD0RG_0RE0LD_1LF1RA_0LC---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20068_12 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LD1RG_0RE0LD_1LF1RA_0LC0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20068_13 : ~halts (TM_from_str "1RB1RB_1RC1RE_0RD1RC_1LE1RB_0LF---_1RG0LG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20068_14 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD0LA_0LF1LE_0LG0LD_0RA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LE_1RD0RA_0RF1RE_0RG0RD_0LA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
