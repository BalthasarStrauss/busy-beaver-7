(* SBC7_19614.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19614) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19614_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA---_0RE1LC_0RC1RF_0RG0LD_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19614_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA---_0RE1LC_1LC1RF_0RG0LD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19614_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA---_0RE1LC_1RC1RF_0RG0LD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19614_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RG_0LE0LC_0LG1RF_0LC---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LG_0RE0RC_0RG1LF_0RC---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19614_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_1RB0LE_1LC0LD_---1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_1LB0RE_1RC0RD_---1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19614_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_1RB0LE_1LC0LE_---1LG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_1LB0RE_1RC0RE_---1RG_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19614_06 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_1RB0LE_1LC0LE_---1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_1LB0RE_1RC0RE_---1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19614_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LB0RD_1RE0LF_0RB1LD_0RA0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19614_08 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LB0RG_0LE---_0LC0LF_1LE1LC_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RB0LG_0RE---_0RC0RF_1RE1RC_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19614_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD---_0RE0LD_1LF1RG_1LA0RD_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19614_10 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1LF_0LF0LE_0LG0LC_1RD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1RF_0RF0RE_0RG0RC_1LD0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19614_11 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1LF_1RB1LE_1LC0LE_---1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1RF_1LB1RE_1RC0RE_---1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19614_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RA_0RG1RE_1LF1LG_0RD0LA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19614_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RA_0RG1RE_1LF1LG_1RB0LA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19614_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RF_1LE1RE_0LA0LA_1RG1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
