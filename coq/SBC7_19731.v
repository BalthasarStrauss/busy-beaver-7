(* SBC7_19731.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19731) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19731_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_1LA---_1LF1LB_0LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LE_1RA---_1RF1RB_0RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19731_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA---_0RE1LB_1RB1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19731_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA---_0RF1LB_1RB1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19731_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA0RB_0RE0LB_0RD1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19731_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LA_0LA1RF_0LD1LF_0RB---_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19731_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LE_1LE1RB_0RB0LF_0LA1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19731_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RC_1LE1RB_0RB0LF_0LA1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19731_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RG_0RE1LB_1LF0LB_0LA0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LG_0LE1RB_1RF0RB_0RA0RF_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19731_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RG_1LA1RB_0RF0LE_1RE0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19731_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RG_1LA1RB_0RF0LE_1RE0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19731_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1RA_1RE1LF_0LA0LF_0RC0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19731_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1RG_1LA1RB_0RF0LE_1RE0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19731_12 : ~halts (TM_from_str "1RB1LE_0RC1LA_0RD1RD_1LB0RF_1RF0LG_0RE1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_0LD1LD_1RB0LF_1LF0RG_0LE1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19731_13 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LB0RD_1RC0RF_1LF0LB_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RB0LD_1LC0LF_1RF0RB_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19731_14 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LB0RD_1RC0RF_1LF0LG_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RA_1RB0LD_1LC0LF_1RF0RG_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
