(* SBC7_14257.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14257) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14257_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA0LE_0RA1RG_1LG0RD_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14257_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA0RA_0RA1RG_1LG0RE_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14257_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA0RE_0RA0RG_1LG1RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14257_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1RA1LE_1LF1LA_0LA0RG_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_1LA1RE_1RF1RA_0RA0LG_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_14257_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1LD_0LE---_1RF0LA_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14257_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA1RD_---0LE_0RG1RF_0RB1RC_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14257_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LB0LD_1LA---_0LF1LA_0LG0RA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RB0RD_1RA---_0RF1RA_0RG0LA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14257_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LC0LD_1LA---_0LF1LA_0LG0RA_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RC0RD_1RA---_0RF1RA_0RG0LA_1LE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14257_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LC0LD_1LA---_0LF1LA_0LG0RF_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RC0RD_1RA---_0RF1RA_0RG0LF_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14257_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD0LC_1RE0LE_0RA0LE_1LG0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14257_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD0LD_1LA---_0LF0RC_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD0RD_1RA---_0RF0LC_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14257_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD1RC_1RE1LB_0RB1LA_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD1LC_1LE1RB_0LB1RA_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14257_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_0RC1RA_1RF0LA_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14257_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1RC---_0LF1LA_0LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE0RD_1LC---_0RF1RA_0RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14257_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1RC---_0LF1LA_0LG0RA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE0RD_1LC---_0RF1RA_0RG0LA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
