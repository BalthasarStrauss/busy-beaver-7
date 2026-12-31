(* SBC7_14373.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14373) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14373_00 : ~halts (TM_from_str "1RB0LG_1LC---_0LA1RD_1RE1RD_0RF0RB_1RC1RE_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14373_01 : ~halts (TM_from_str "1RB0LG_1LC---_0LC0RD_1RA0LE_1LF1RC_1LD0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_0RC0LD_1LA0RE_1RF1LC_1RD0RF_0LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14373_02 : ~halts (TM_from_str "1RB0LG_1LC---_0LD1LC_1RD1RE_0RA0RF_1RE0RG_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14373_03 : ~halts (TM_from_str "1RB0LG_1LC---_0LD1LC_1RD1RE_0RA0RF_1RE1RA_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14373_04 : ~halts (TM_from_str "1RB0LG_1LC---_0LD1LC_1RD1RE_0RA0RF_1RE1RG_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14373_05 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14373_06 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14373_07 : ~halts (TM_from_str "1RB0LG_1LC---_0LF0LD_1RE0RC_0RF0RG_0LA1RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14373_08 : ~halts (TM_from_str "1RB0LG_1LC---_0LG1RD_0RF0RE_1LF0RC_1RC0RB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14373_09 : ~halts (TM_from_str "1RB0LG_1LC---_0RC0LD_1RE0LA_0RF0RG_0LA1RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14373_10 : ~halts (TM_from_str "1RB0LG_1LC---_0RE0LD_1RC1LE_0LA0RF_0LD0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_0LE0RD_1LC1RE_0RA0LF_0RD0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14373_11 : ~halts (TM_from_str "1RB0LG_1LC---_0RE0LD_1RE1LF_0RF0RD_0LA0RG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_0LE0RD_1LE1RF_0LF0LD_0RA0LG_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14373_12 : ~halts (TM_from_str "1RB0LG_1LC---_0RE0LD_1RE1LF_0RF0RF_0LA0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_0LE0RD_1LE1RF_0LF0LF_0RA0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14373_13 : ~halts (TM_from_str "1RB0LG_1LC---_1RA1RD_0LA1LE_0LD0LF_1RC1LD_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LA1LD_0RA1RE_0RD0RF_1LC1RD_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14373_14 : ~halts (TM_from_str "1RB0LG_1LC---_1RB0LD_1LE1RG_1RF0LA_1RD0RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
