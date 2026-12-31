(* SBC7_15786.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15786) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15786_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RB0LD_1RE1LG_0LB0LC_0RG---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_0LB0RD_1LE1RG_0RB0RC_0LG---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15786_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RD1RD_0LG0RE_1LF1RB_0LA---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_0LD1LD_0RG0LE_1RF1LB_0RA---_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15786_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RG0RA_0LE---_0RA0LG_1RC1RA_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15786_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LF0RA_0LE0LG_1LA0LE_0LC0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RF0LA_0RE0RG_1RA0RE_0RC0LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15786_04 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LF0RA_0LE0LG_1LA0LE_0LC0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RF0LA_0RE0RG_1RA0RE_0RC0LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15786_05 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LF0RA_0LE1RF_1LA0LG_0LC0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RF0LA_0RE1LF_1RA0RG_0RC0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15786_06 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RC1RA_---0LE_1LC1RB_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15786_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RC1RA_---0LE_1LC1RB_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15786_08 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB0LG_1LD0RA_0RE0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15786_09 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB0LG_1LF0RA_0RE0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15786_10 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB0LG_1RB0RA_0RE0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15786_11 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LF_1LD0RA_0RE0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15786_12 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LF_1RB0RA_0RE0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15786_13 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LG_1LD0RA_0RE0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15786_14 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LG_1LD0RA_0RE0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
