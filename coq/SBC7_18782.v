(* SBC7_18782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18782_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE1RD_---1RE_1LF0RA_1RE0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18782_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LB_1RB0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RB_1LB0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18782_02 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LB_1RB0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RB_1LB0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=8 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18782_03 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE1RG_1RC0LA_1RD1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 8%nat E F A [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18782_04 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RA0LD_0LE0LD_1RF1RB_0RA---_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18782_05 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RA0LD_0LE0LD_1RF1RB_0RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18782_06 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RA0LD_1RE0LD_0LF0RA_0RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18782_07 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RA0LD_1RE0LD_0LF0RE_0RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18782_08 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RE0LD_1LC1RB_---1RF_1RG1RA_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18782_09 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RE0LD_1LC1RD_---1RF_1RG1RA_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18782_10 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RE0LD_1LC1RG_---1RF_1RD1RA_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18782_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0LD_0RE1LG_1LF0RA_1RC0RA_1RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18782_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0RB_0RE1LC_1LF1RG_0LG1RA_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18782_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LB0LD_1RA0LE_0LF0RB_0RA1RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18782_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE0LD_1RA0LE_0LF0RB_0RA1RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
