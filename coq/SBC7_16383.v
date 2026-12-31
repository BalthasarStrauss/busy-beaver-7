(* SBC7_16383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_16383_00 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1LA_1RE0RG_1LF0RB_0LA0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16383_01 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD0RA_1LE0LB_1LF1LC_0LG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_0RD0LA_1RE0RB_1RF1RC_0RG0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16383_02 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD0RA_1LE0LD_1LF1LC_0LG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_0RD0LA_1RE0RD_1RF1RC_0RG0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16383_03 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD0RA_1LE0LG_1LF1LC_0LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_0RD0LA_1RE0RG_1RF1RC_0RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16383_04 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD0RA_1LE0LG_1LF1LC_0LA0LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_0RD0LA_1RE0RG_1RF1RC_0RA0RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16383_05 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD0RA_1LE1LG_1LF1LC_0LA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_0RD0LA_1RE1RG_1RF1RC_0RA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16383_06 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RD_0LE1RB_1RB1LC_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LD_0RE1LB_1LB1RC_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16383_07 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD1LB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD1RB_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16383_08 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD1LB_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD1RB_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16383_09 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD0RA_1LE0LB_1LF1LC_0LA0LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0RD0LA_1RE0RB_1RF1RC_0RA0RD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16383_10 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD0RA_1LE0LB_1LF1LC_0LA0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0RD0LA_1RE0RB_1RF1RC_0RA0LE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16383_11 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0LA_1RE1LB_1LA---_1LG0RB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD0RA_1LE1RB_1RA---_1RG0LB_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16383_12 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1RE1RA_0LA0RF_0LE0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16383_13 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1RE1RA_0LA1LF_0LE0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16383_14 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RF_1LE1RG_0RA0LE_0LG---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
