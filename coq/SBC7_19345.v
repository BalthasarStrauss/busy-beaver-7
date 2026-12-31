(* SBC7_19345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19345_00 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RG_1RE0LG_0LA---_1RC1LE_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19345_01 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RG_1RE1LA_0LA---_0LG1LE_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19345_02 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RG_1RE1LA_0LA---_1RC1LE_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19345_03 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RG_1RE1LA_0LD---_0LG1LE_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19345_04 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RG_1RE1RE_0LA---_0LG1LE_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19345_05 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD0RA_1RD1RE_1LF0LE_1RC0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19345_06 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_1LG0LE_1LB1LF_0LD0LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_1RG0RE_1RB1RF_0RD0RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19345_07 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_1LG0LE_1LB1LF_0LD1RE_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_1RG0RE_1RB1RF_0RD1LE_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19345_08 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0LG_1LF1LE_1LD0LD_1RA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0RG_1RF1RE_1RD0RD_1LA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19345_09 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0RE_0RA0LE_1RB1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19345_10 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1RC_1LF1LE_1LD0LD_1RA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD1LC_1RF1RE_1RD0RD_1LA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19345_11 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0RE_0LE0LE_1LA1LF_---0LD_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19345_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0LA0LA_0RF0RG_0RD1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19345_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0RF0LA_0RC0RG_1RC---_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19345_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1LF_1RF0LE_1RF0LC_0RG---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA1RF_1LF0RE_1LF0RC_0LG---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
