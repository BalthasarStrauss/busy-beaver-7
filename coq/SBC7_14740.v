(* SBC7_14740.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14740) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14740_00 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1LF_0LE0LG_1RB1LC_0RA---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1RF_0RE0RG_1LB1RC_0LA---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14740_01 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1LF_0LE0LG_1RB1LC_0RA---_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1RF_0RE0RG_1LB1RC_0LA---_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14740_02 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1LF_0LE1RF_1RB1LC_0RA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1RF_0RE1LF_1LB1RC_0LA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14740_03 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RA_0LE0RF_1RB1RC_0RB0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14740_04 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RA_1LE---_0RB1RF_0RC0LF_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14740_05 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RA_1LE---_0RB1RF_0RC0LF_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14740_06 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RE_0LE0LB_0RG1RF_0LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14740_07 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RE_0LE0RB_1RF0LF_0RC1LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14740_08 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RF_0LE---_0RG0LF_1RE0LB_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14740_09 : ~halts (TM_from_str "1RB0RD_0RC0LG_1RD1RA_1LC0LE_---1LF_0LA0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14740_10 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LB1RD_0LE0LG_1RA0LF_1LE1RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14740_11 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LB1RD_0LE1RB_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14740_12 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LC0LD_1RB0LE_1LF1RC_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_14740_13 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD0RF_1LA1RE_1RB1LF_---0LG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_14740_14 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD0RF_1LA1RE_1RB1LF_---0LG_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
