(* SBC7_16805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16805_00 : ~halts (TM_from_str "1RB1RD_0LC0LD_1RA1LA_1RE1LC_0RC0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16805_01 : ~halts (TM_from_str "1RB1RD_0LC0LD_1RA1LA_1RE1LC_0RC0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16805_02 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RD1LD_0RE0LF_0RG1RF_0LB---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16805_03 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RD1LD_0RE0LG_0RF0LE_1RA0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16805_04 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RG1RD_1RE0RB_1LF0RA_1LC1LD_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16805_05 : ~halts (TM_from_str "1RB1RD_0LC0LF_0RD1LB_0LE0RF_1RF0LC_0RG---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16805_06 : ~halts (TM_from_str "1RB1RD_0LC0LF_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16805_07 : ~halts (TM_from_str "1RB1RD_0LC0LF_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16805_08 : ~halts (TM_from_str "1RB1RD_0LC0LF_1LA0RD_0RE0LD_1LC1RG_---1RD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16805_09 : ~halts (TM_from_str "1RB1RD_0LC0LF_1LD0RD_0LE1RB_1RF1LC_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RF_1RD0LD_0RE1LB_1LF1RC_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16805_10 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LD0RD_1RE---_0RF0LA_1LF1LB_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RG_1RD0LD_1LE---_0LF0RA_1RF1RB_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16805_11 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RG_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16805_12 : ~halts (TM_from_str "1RB1RD_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16805_13 : ~halts (TM_from_str "1RB1RD_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16805_14 : ~halts (TM_from_str "1RB1RD_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.
