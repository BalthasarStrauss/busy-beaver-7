(* SBC7_16575.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16575) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_16575_00 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1LE_0LF1LC_0LA0RB_1RB0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1RE_0RF1RC_0RA0LB_1LB0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_16575_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1LE_0LF1LC_0LA0RB_1RB0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1RE_0RF1RC_0RA0LB_1LB0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16575_02 : ~halts (TM_from_str "1RB1LG_1RC0RG_0LD0LD_0LE1LD_1RF1RB_0RA---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16575_03 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD---_1RE0LG_1LF0RB_0LA0RA_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16575_04 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD0LB_0LE1RA_1RF0LE_1LA---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16575_05 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD---_0RF0LE_1LA0RC_1LE1RB_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD---_0LF0RE_1RA0LC_1RE1LB_0RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16575_06 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD1RB_1LE0RA_0LA0LF_---1LB_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16575_07 : ~halts (TM_from_str "1RB1LG_1RC1LA_1RD0RD_0RE---_1RF0LF_0LB0RA_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A D [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16575_08 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LB0RD_1RE1LC_1RG0RF_0RC---_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_16575_09 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RF_1LE0LD_0LA0RE_1LD0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RB_1RD0LF_1RE0RD_0RA0LE_1RD0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_16575_10 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RF_1LE0LD_0LA0RE_1LD0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RB_1RD0LF_1RE0RD_0RA0LE_1RD0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16575_11 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD1RF_0LE0LE_1RA1LC_---0RG_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16575_12 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD1RF_1LA0LE_1RA1LC_---0RG_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16575_13 : ~halts (TM_from_str "1RB1LG_1RC1LC_0LD0RA_1LB0RE_1RF0LC_0RG0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RC_0RD0LA_1RB0LE_1LF0RC_0LG0RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16575_14 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB---_1RA0LE_1LF0RG_0LB0RG_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
