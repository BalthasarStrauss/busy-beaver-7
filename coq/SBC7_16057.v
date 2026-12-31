(* SBC7_16057.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16057) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16057_00 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0LF_1LE0LE_1LF0RA_0LG---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD0RF_1RE0RE_1RF0LA_0RG---_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16057_01 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_0LA1LF_0RF0RG_---1LD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16057_02 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_1RE1LA_0LA0RF_0RG0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16057_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_0LD0RG_1RE0LE_0RF0LE_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16057_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16057_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_0LD0RG_1RE0LE_0RF1RC_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16057_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_0LD1LD_0RE---_1LF0RF_0LA1RG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_0RD1RD_0LE---_1RF0LF_0RA1LG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16057_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_0RD0LG_1LE0RE_0LF1LG_1LA1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_0LD0RG_1RE0LE_0RF1RG_1RA1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16057_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_0RD0RB_1LE1RA_1LA1RF_---1RG_0LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16057_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_0RD0RE_1LE1RF_0LF---_1RC1LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16057_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0LC_0LA1RF_0LB0LG_0LA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0RC_0RA1LF_0RB0RG_0RA0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16057_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0LC_0LA1RF_0LB0LG_0LA0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0RC_0RA1LF_0RB0RG_0RA0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16057_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0LC_0LA1RF_0LB1LD_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0RC_0RA1LF_0RB1RD_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16057_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0LC_0LA1RF_0LB1LF_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0RC_0RA1LF_0RB1RF_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16057_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0LC_0LA1RF_0LB1LG_0LA0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0RC_0RA1LF_0RB1RG_0RA0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
