(* SBC7_18960.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18960) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_18960_00 : ~halts (TM_from_str "1RB0RD_1LC0LA_0RE1LA_0LE1RC_1LF1RG_0LB---_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_18960_01 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LD0LB_1RE1RG_1RF1RB_0RA0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18960_02 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_---0RE_1RF1LA_1LC0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18960_03 : ~halts (TM_from_str "1RB0RD_1LC0LC_1LA1RD_0RG0LE_1LG1LF_0RB---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RC_1RA1LD_0LG0RE_1RG1RF_0LB---_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18960_04 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LF0RA_0RE---_1RF1LG_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18960_05 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LF0RA_0RE---_1RF1RF_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18960_06 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LF0RA_0RE1LC_1LC1RF_1RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18960_07 : ~halts (TM_from_str "1RB0RD_1LC0LD_0RE0RD_0RE1RC_1LF1RG_0LB---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_18960_08 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RA0RD_0RE1RD_1LF1RG_0LB---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18960_09 : ~halts (TM_from_str "1RB0RD_1LC0LE_---0RA_0RE1LC_1LF1RG_0LG0RB_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18960_10 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LD0LC_1RE0LA_0RF0RB_0RG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_0RD0RC_1LE0RA_0LF0LB_0LG---_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18960_11 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LD_1LB0RE_0RF1LG_0LB1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RD_1RB0LE_0LF1RG_0RB1RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18960_12 : ~halts (TM_from_str "1RB0RD_1LC0LF_---1RD_1RA1RE_1LB0LA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18960_13 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0LF_0RF0RE_0LG0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18960_14 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0RD_1RC1RF_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
