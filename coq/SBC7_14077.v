(* SBC7_14077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14077_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14077_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14077_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14077_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RC0LE_1LD1RE_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14077_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RF_1RB0LA_1LF1LC_0LG1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LF_1LB0RA_1RF1RC_0RG1LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14077_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_0RD1LA_0LB0LD_1LE1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LG_0LD1RA_0RB0RD_1RE1LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_14077_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_1LG0LA_1LA1LF_1RB---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LG_1RG0RA_1RA1RF_1LB---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D G [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14077_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LA_0RA1LA_0LB0LG_1LE0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1RA_0LA1RA_0RB0RG_1RE0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14077_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LA_0RA1LA_0LB0LG_1LE1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1RA_0LA1RA_0RB0RG_1RE1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14077_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LA_0RD1LA_0LB0LG_1LE1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1RA_0LD1RA_0RB0RG_1RE1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14077_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LB_0RG0LA_1RC0LB_---1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14077_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LB_1RE0LA_1RC0LB_0RG1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14077_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RA_0RB0LA_1LA1LD_1RG---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14077_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RC_0LF1LE_0LG0LD_0RA---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LC_0RF1RE_0RG0RD_0LA---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14077_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0LB0LE_1LF0RC_1RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LD_0RB0RE_1RF0LC_1LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
