(* SBC7_14298.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14298) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14298_00 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LG0LB_0LA0RE_0LC1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RG0RB_0RA0LE_0RC1RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14298_01 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LG0LB_0LA0RE_0LC1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RG0RB_0RA0LE_0RC1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14298_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LG0LB_0LA0RE_0LC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RG0RB_0RA0LE_0RC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14298_03 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LG0LB_0LA0RF_0LC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RG0RB_0RA0LF_0RC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_14298_04 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD---_1LE1RF_1RA0LB_1RG0LE_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14298_05 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD1LA_1LC0RE_1RD1LE_---1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD1RA_1RC0LE_1LD1RE_---1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14298_06 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD---_1RG1LE_0LG0RB_0LC0RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD---_1LG1RE_0RG0LB_0RC0LF_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14298_07 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1RD_1RE0RG_0LA---_0LA1RG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14298_08 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RB_1LE0RF_0LA0LD_1RB1LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B C [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14298_09 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RD_1RE0LF_0RF1RB_1LA0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14298_10 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD1LA_0RA0RE_0RG0LC_1LE---_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14298_11 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD1LG_0LG0LE_---1RF_0LC1LA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD1RG_0RG0RE_---1LF_0RC1RA_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14298_12 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD1RE_1LB0LD_1LA0RB_---0RD_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD1LE_1RB0RD_1RA0LB_---0LD_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14298_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LC0RD_1LD1LE_1LA1LG_1LE0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_0RC0LD_1RD1RE_1RA1RG_1RE0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14298_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RE_1LC1LE_0RA---_1LA0LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
