(* SBC7_16804.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16804) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16804_00 : ~halts (TM_from_str "1RB1RD_0LC0LA_1LA0RD_0RE0LD_1LF1RG_1LA---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16804_01 : ~halts (TM_from_str "1RB1RD_0LC0LA_1LA0RD_0RE0LD_1LF1RG_1LA---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16804_02 : ~halts (TM_from_str "1RB1RD_0LC0LA_1LA0RD_0RE0LD_1RF---_1LG0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16804_03 : ~halts (TM_from_str "1RB1RD_0LC0LA_1LA0RD_0RE1RF_1LF1RG_0LG---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16804_04 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RD1LB_0RE0LA_1RA1RF_0RG---_1LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16804_05 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RD1LB_0RE0LG_1RA1RF_0RG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16804_06 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RD1LB_0RE1LA_1RA1RF_0RG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16804_07 : ~halts (TM_from_str "1RB1RD_0LC0LC_0RF1RD_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16804_08 : ~halts (TM_from_str "1RB1RD_0LC0LC_1RD1LD_0RE0LF_0RG1RA_0LB---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16804_09 : ~halts (TM_from_str "1RB1RD_0LC0LC_1RD1LD_0RE0LF_0RG1RA_0LB---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16804_10 : ~halts (TM_from_str "1RB1RD_0LC0LC_1RD1LD_0RE0LG_0RF0LE_1RA0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_16804_11 : ~halts (TM_from_str "1RB1RD_0LC0LD_---1LD_1LE0RF_1LF1LB_1RG0LD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RD_---1RD_1RE0LF_1RF1RB_1LG0RD_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_16804_12 : ~halts (TM_from_str "1RB1RD_0LC0LD_1LD1LB_0RE1LG_0RA0LF_1RD---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RD_1RD1RB_0LE1RG_0LA0RF_1LD---_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E C D [0] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_16804_13 : ~halts (TM_from_str "1RB1RD_0LC0LD_1LD1LB_1RE1LG_0LE0RF_0RA---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RD_1RD1RB_1LE1RG_0RE0LF_0LA---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E C D [1] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_16804_14 : ~halts (TM_from_str "1RB1RD_0LC0LD_1LD1LB_1RE1LG_0LE0RF_0RA---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RD_1RD1RB_1LE1RG_0RE0LF_0LA---_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E C D [1] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
