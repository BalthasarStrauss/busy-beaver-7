(* SBC7_20118.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20118) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20118_00 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LD0RA_0LE1RD_0LG1RF_1LB0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_1RD0LA_0RE1LD_0RG1LF_1RB0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20118_01 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LD0RA_0LG1RE_1LB1RE_1LB0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_1RD0LA_0RG1LE_1RB1LE_1RB0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20118_02 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LD0RA_1LE1RD_1LG1LF_1LB0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_1RD0LA_1RE1LD_1RG1RF_1RB0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20118_03 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LD0RA_1LE1RD_1LG1LF_1LB0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_1RD0LA_1RE1LD_1RG1RF_1RB0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20118_04 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LD0RA_1LE1RD_1LG1LF_1LB0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_1RD0LA_1RE1LD_1RG1RF_1RB0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20118_05 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LD0RA_1LG1RE_1LB1RE_1LB0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_1RD0LA_1RG1LE_1RB1LE_1RB0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20118_06 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RD0LB_0RF0RE_1RA---_1LF1RG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20118_07 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LD0LB_1LE0RF_1RA1LB_1RD1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RD0RB_1RE0LF_1LA1RB_1LD1LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20118_08 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LD0RA_1LE1RD_0RA1LF_---0LB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_1RD0LA_1RE1LD_0LA1RF_---0RB_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20118_09 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LD0RA_1LE1RD_0RA1LF_---1RB_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_1RD0LA_1RE1LD_0LA1RF_---1LB_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20118_10 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LD0RA_1RC1LE_0RF---_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_1RD0LA_1LC1RE_0LF---_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20118_11 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LE0RD_---1RC_1LF1RE_0RA1LG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_1RE0LD_---1LC_1RF1LE_0LA1RG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20118_12 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF1LD_0LE1RD_0LC0RD_0RG---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20118_13 : ~halts (TM_from_str "1RB1RC_1LC1RB_1RD0LB_1LA1RE_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20118_14 : ~halts (TM_from_str "1RB1RC_1LC1RB_1RD0LB_1LA1RE_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
