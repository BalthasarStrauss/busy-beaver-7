(* SBC7_16634.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16634) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16634_00 : ~halts (TM_from_str "1RB1RB_0RC1LD_1LA1RE_---0LE_0RG0LF_1RC1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16634_01 : ~halts (TM_from_str "1RB1RB_0RC1LD_1RD1RE_1LE0LF_0RA0LB_1RB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RD_1LD1LE_1RE0RF_0LA0RB_1LB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16634_02 : ~halts (TM_from_str "1RB1RB_0RC1LE_0LD1LA_0RE0LF_1LF0RA_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RE_0RD1RA_0LE0RF_1RF0LA_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16634_03 : ~halts (TM_from_str "1RB1RB_0RC1LE_0LD1LG_0RE0LF_1LF0RA_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RE_0RD1RG_0LE0RF_1RF0LA_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16634_04 : ~halts (TM_from_str "1RB1RB_0RC1LE_0RD0RE_1LE1RA_0LF0RG_0LG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_16634_05 : ~halts (TM_from_str "1RB1RB_0RC1LE_1LD1RF_1LB1LE_0LF0LG_0RA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RE_1RD1LF_1RB1RE_0RF0RG_0LA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [0;0;1;1] [0;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16634_06 : ~halts (TM_from_str "1RB1RB_0RC1LE_1LD1RF_1LB1RA_0LF0LG_0RA0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RE_1RD1LF_1RB1LA_0RF0RG_0LA0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16634_07 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LD1LA_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RF_1RD1RA_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16634_08 : ~halts (TM_from_str "1RB1RB_0RC1LF_1RD0LE_1LE0LF_1RA0LD_0LG0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16634_09 : ~halts (TM_from_str "1RB1RB_0RC1LF_1RD1LE_1LE0LF_1RA0LD_0LG0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16634_10 : ~halts (TM_from_str "1RB1RB_0RC1LG_1LD0RF_0LE0LB_1RF1LC_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RG_1RD0LF_0RE0RB_1LF1RC_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16634_11 : ~halts (TM_from_str "1RB1RB_0RC1LG_1LD1RE_0LE---_1RF0LB_0RA1RD_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_16634_12 : ~halts (TM_from_str "1RB1RB_0RC1RB_1RD1RE_0LE0RG_1LF1LF_0LB0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16634_13 : ~halts (TM_from_str "1RB1RB_0RC1RC_0LD---_1LE0RG_0LF0LC_1RF0RD_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16634_14 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LD1RE_0LE0RF_1RF0LB_0RA0LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
