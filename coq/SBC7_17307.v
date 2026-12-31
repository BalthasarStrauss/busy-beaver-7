(* SBC7_17307.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17307) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17307_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RE1LB_1RC1LF_---0RA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17307_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LB_0RA---_1RF0LA_0RG1RD_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RB_0LA---_1LF0RA_0LG1LD_1RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17307_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LC_1RD0LB_1RF0RC_1LB1RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD1RC_1LD0RB_1LF0LC_1RB1LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17307_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LE0LD_0RC1LC_1RA1RF_1RC0RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17307_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LE0LD_0RD1LC_1RA1RF_1RC0RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17307_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LE0LD_1RA1LC_1RA1RF_1RC0RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17307_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LE1RD_0LE0LD_1LF0RC_1RA1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_0RE1LD_0RE0RD_1RF0LC_1LA1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17307_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LF0LD_1RA0LB_1RA1LF_1RF0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17307_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RB0LD_1LA0LG_1RF---_1RG0RC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17307_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB0LE_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17307_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RE0LD_1LA0RB_1RF0LB_0LF1RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17307_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RF0LD_1LA0RF_1RD---_0RB0LD_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17307_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RF0LD_1LE1LF_0RF1RC_0LD1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17307_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RG0LD_0LE---_0LF0RD_1RC0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17307_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RG0LD_0LE---_0LF0RD_1RC0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
