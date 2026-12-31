(* SBC7_14289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14289_00 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0LF_1LE0LD_1LA1LG_0LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0RF_1RE0RD_1RA1RG_0RD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14289_01 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0LG_0LF1LE_0LC0LD_0RA---_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0RG_0RF1RE_0RC0RD_0LA---_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14289_02 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0LG_1LF1LE_0LC0LD_0RA---_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0RG_1RF1RE_0RC0RD_0LA---_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14289_03 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RB_1LA1LE_1RC0LC_0LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LB_1RA1RE_1LC0RC_0RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B C F [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14289_04 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LE_0RC1LD_1LA1LB_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RE_0LC1RD_1RA1RB_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14289_05 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RA_0LE---_1RA1LE_0RC1LG_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14289_06 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RG_1LE0RA_1RA1RF_0RD1LC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_14289_07 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD1LD_1LE0LA_0LA0RC_1RG0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD1RD_1RE0RA_0RA0LC_1LG0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_14289_08 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD1LD_1LE0LA_1RC0RC_1RG0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD1RD_1RE0RA_1LC0LC_1LG0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_14289_09 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD1LD_1LE0LA_1RC1LE_1RG0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD1RD_1RE0RA_1LC1RE_1LG0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14289_10 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0RE_---1RE_1LA1RB_0LE0RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14289_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LB_1LE1RA_0LF1RA_1RC1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14289_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LE_1LE---_1LF1RB_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0RE_1RE---_1RF1LB_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14289_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LE_1LE0RA_0LA1RA_0RA1LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_14289_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LF_0LD1LE_0LA1LC_1LE0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0RF_0RD1RE_0RA1RC_1RE0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
