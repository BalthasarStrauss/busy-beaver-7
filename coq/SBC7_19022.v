(* SBC7_19022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19022_00 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1LD_0LE0RE_0LF1RF_1LC0RA_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RG1RD_0RE0LE_0RF1LF_1RC0LA_1LF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19022_01 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1RD_1RE0LE_0RC0RF_0LC---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19022_02 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LG_1RF0RE_1RC0RB_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19022_03 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LG_1RF0RE_1RC0RB_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19022_04 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LG_1RF0RE_1RC0RD_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19022_05 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1RE1LG_1RF0RE_1LC0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19022_06 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_0LE1LD_0RF1RB_1LC0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19022_07 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_0LE1LD_0RF1RF_1LC0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19022_08 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_0RE0LB_1LF0RF_1LC0RG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19022_09 : ~halts (TM_from_str "1RB0RE_1LC---_1RF1LD_1LE1LA_0LF0LD_1LC0RG_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1LF1RD_1RE1RA_0RF0RD_1RC0LG_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19022_10 : ~halts (TM_from_str "1RB0RE_1LC---_1RF1LD_1LE1LA_0LF0LD_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1LF1RD_1RE1RA_0RF0RD_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19022_11 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD1LC_1RA0LF_0RD0LE_0LC1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD1RC_1LA0RF_0LD0RE_0RC1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19022_12 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LD0RB_1RE1LC_0RF1LG_1LC1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19022_13 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_1LC1RE_1LA1RF_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_19022_14 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RF1LD_1LE1LG_0LC1LE_0RF0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LF1RD_1RE1RG_0RC1RE_0LF0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.
