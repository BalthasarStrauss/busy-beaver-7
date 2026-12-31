(* SBC7_14764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14764_00 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RE0LD_1LA1LF_1RB1LF_0LG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0LE0RD_1RA1RF_1LB1RF_0RG---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14764_01 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RE0LD_1LA1LF_1RB1LF_0LG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0LE0RD_1RA1RF_1LB1RF_0RG---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14764_02 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0LD_0LC0LG_1LF0RF_1LA0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RA0RD_0RC0RG_1RF0LF_1RA0LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14764_03 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LB_1LC1RF_0RC1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14764_04 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LB_1LC1RF_0RC1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14764_05 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LE_1LC1RF_0RC0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14764_06 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LE_1LC1RF_0RC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14764_07 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LF1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RF1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_14764_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0RD_1LA0LB_1RG0RF_---1RE_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_14764_09 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LE0LD_1RA0LF_0LC0RB_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RE0RD_1LA0RF_0RC0LB_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C E [0] [0] [1] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_14764_10 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LE0LD_1RA0LF_0LC0RB_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RE0RD_1LA0RF_0RC0LB_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C E [0] [0] [1] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_14764_11 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LE0LD_1RA0LF_0LC0RB_1LD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RE0RD_1LA0RF_0RC0LB_1RD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C E [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14764_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RB1RD_0RB1LE_1RA0LF_1LC1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14764_13 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RF0LD_1LA1LF_0LC1LF_0LG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1LF0RD_1RA1RF_0RC1RF_0RG---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14764_14 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RF0LD_1LA1LF_1RB1LF_0LG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1LF0RD_1RA1RF_1LB1RF_0RG---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
