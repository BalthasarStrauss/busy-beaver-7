(* SBC7_13045.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13045) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13045_00 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RF_1LE0RB_0RA0RB_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13045_01 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD0RD_1LE0LE_0RA1RF_---0LG_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD0LD_1RE0RE_0LA1LF_---0RG_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13045_02 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0LG_0RE0RF_1LF1RC_0LC---_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13045_03 : ~halts (TM_from_str "1RB0LA_0RC0RB_0LD1RF_1LE1LB_1RF0LA_1RD1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_13045_04 : ~halts (TM_from_str "1RB0LA_0RC0RD_1RD---_1LE0RA_1LG1LF_1RF0LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1LD---_1RE0LA_1RG1RF_1LF0RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E G [0] [1] [1;0] [1] [0;1;0;1;0;1] [0;1;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13045_05 : ~halts (TM_from_str "1RB0LA_0RC0RF_0LD1RE_1LA0RB_0RD1RG_1LG1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13045_06 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RF_1LE1LB_1RC0LA_1RD---_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13045_07 : ~halts (TM_from_str "1RB0LA_0RC1LE_0LD1RF_1LE0LG_1RC0LA_1RD---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13045_08 : ~halts (TM_from_str "1RB0LA_0RC1LE_0LD1RF_1LE1RF_1RD0LA_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13045_09 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA0LF_1RD---_0RB0RF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13045_10 : ~halts (TM_from_str "1RB0LA_0RC1LG_1RD1RF_1LE1RG_1LG0LC_0RG---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G C G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13045_11 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LC_0RC1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13045_12 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LF_0RC1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13045_13 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0RD_0RC1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13045_14 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RF_0RD1LB_0RG---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.
