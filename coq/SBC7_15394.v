(* SBC7_15394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=110101 d1=110110 d1a=- *)
Lemma sbc7_15394_00 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LB_1RE0RA_0RB1RF_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;1;0] [0] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15394_01 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LE_1LA0LB_0RF0LG_1LB1RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD1RE_1RA0RB_0LF0RG_1RB1LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15394_02 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LG_1LE0RE_0LF0RB_1RC1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0LD0RG_1RE0LE_0RF0LB_1LC1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15394_03 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD---_0LE0LG_1RF0LG_0RG0RF_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_15394_04 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD0LG_1RE1LD_0LF0LB_0RC1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_0LD0RG_1LE1RD_0RF0RB_0LC1LG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B G [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15394_05 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD0RF_1RB0LE_1LD1RE_1RC0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15394_06 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD0RF_1RB0LE_1LD1RE_1RC1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15394_07 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LE_1RC0LB_0LF0RA_0RG0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0RE_1LC0RB_0RF0LA_0LG0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A F [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15394_08 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LE_1RC0LG_0LF0RA_0RD0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0RE_1LC0RG_0RF0LA_0LD0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15394_09 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LG_0RE0LD_0LB1RB_0RG---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0RG_0LE0RD_0RB1LB_0LG---_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15394_10 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LG_0RE0LD_0LB1RE_0RG---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0RG_0LE0RD_0RB1LE_0LG---_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15394_11 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0RB_1LE1LG_1RB0LB_0RE1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0LB_1RE1RG_1LB0RB_0LE1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15394_12 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0RE_0LE1RG_1LA0RD_0RC---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0LE_0RE1LG_1RA0LD_0LC---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15394_13 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD0LB_1RF0RE_0RD0RG_1LC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15394_14 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD0LC_0RB1RE_1LC0RD_0RE0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
