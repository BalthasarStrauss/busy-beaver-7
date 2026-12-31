(* SBC7_15784.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15784) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15784_00 : ~halts (TM_from_str "1RB1LD_1LC1RD_0RE1LA_1RF1RC_1RA0RF_0LD0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15784_01 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA0LC_0RE0LB_1RB1LF_0LG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA0RC_0LE0RB_1LB1RF_0RG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15784_02 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LE0RA_0LC1RD_1LA0LF_0LG1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LD_1RE0LA_0RC1LD_1RA0RF_0RG1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_15784_03 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LA1RD_0LA0RE_1RF1RG_0RB0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15784_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LE0RA_0LE0RF_1RF0LA_0RB1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15784_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LE0RA_0LE1RG_1RF0LA_0RB0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15784_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LE0RD_0RG1RC_1RF0LF_0RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15784_07 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RA0RA_0LE1RG_1RF0LA_0RB0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15784_08 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RA1LD_1LA0RG_0RE1RF_1RG1RC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15784_09 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RE0RA_0LE1RG_1RF0LA_0RB0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15784_10 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_0RA0LB_1LD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_0LA0RB_1RD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15784_11 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_0RA0LB_1RG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_0LA0RB_1LG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15784_12 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_0RA0RA_1LD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_0LA0LA_1RD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15784_13 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_1LB0RA_1LD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_1RB0LA_1RD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15784_14 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_1LB0RA_1RG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_1RB0LA_1LG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
