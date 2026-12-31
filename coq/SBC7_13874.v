(* SBC7_13874.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13874) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13874_00 : ~halts (TM_from_str "1RB0LE_0RC0LA_0RD0LF_1RE0LB_1LC0RA_0LG---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13874_01 : ~halts (TM_from_str "1RB0LE_0RC0LA_0RD0RB_1LD1LE_1RF1LG_0LD1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_0LD0LB_1RD1RE_1LF1RG_0RD1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13874_02 : ~halts (TM_from_str "1RB0LE_0RC0LA_0RD1RC_1LA1LE_1LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_0LD1LC_1RA1RE_1RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13874_03 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LC1RD_0LD0RA_1LF1LB_1RE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1RC1LD_0RD0LA_1RF1RB_1LE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13874_04 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD0RD_0LE0RB_1RB1LF_0LG---_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1RD0LD_0RE0LB_1LB1RF_0RG---_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13874_05 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RF_0LA0RB_0RC0LB_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13874_06 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RF_0LA0RE_0RC0LB_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13874_07 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RF_0LA0RE_0RC0LE_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13874_08 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RF_0LA0RE_0RC0RG_0RD0LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13874_09 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RF_0LA0RE_0RC0RG_0RD0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13874_10 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RF_0LA0RE_0RC0RG_0RD0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13874_11 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD0RA_1LA1LG_1LF1LB_0LA0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD0LA_1RA1RG_1RF1RB_0RA0RD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13874_12 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD0RB_1LD1LE_1LF0RF_0RF1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD0LB_1RD1RE_1RF0LF_0LF1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13874_13 : ~halts (TM_from_str "1RB0LE_0RC0LB_0LD1RG_1LE0LF_1RD1LF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_0RD1LG_1RE0RF_1LD1RF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13874_14 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RA_1RF0RG_0RD---_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
