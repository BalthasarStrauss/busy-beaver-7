(* SBC7_13692.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13692) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13692_00 : ~halts (TM_from_str "1RB0LD_1LC---_0LB0LD_1RE0RC_1LF1RG_0RF1LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13692_01 : ~halts (TM_from_str "1RB0LD_1LC---_0LB0LD_1RE0RC_1LF1RG_1RE1LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13692_02 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1RA_1RF0RE_0LB0RF_0RG1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13692_03 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1RA_1RF0RE_0LB0RF_0RG1LF_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13692_04 : ~halts (TM_from_str "1RB0LD_1LC---_0LE0RA_1LC1RE_1RF1RB_0RD1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13692_05 : ~halts (TM_from_str "1RB0LD_1LC---_0LE0RD_0RF1LC_1RD1RF_0LA1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13692_06 : ~halts (TM_from_str "1RB0LD_1LC---_0LE0RD_1LC1LB_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13692_07 : ~halts (TM_from_str "1RB0LD_1LC---_0LE0RD_1LC1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13692_08 : ~halts (TM_from_str "1RB0LD_1LC---_0LF0RA_0RE0RG_1LB0LB_1RF1RD_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13692_09 : ~halts (TM_from_str "1RB0LD_1LC---_0LG0LD_0LE1LB_1RE0RF_1LD0RG_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13692_10 : ~halts (TM_from_str "1RB0LD_1LC---_0RD0RA_1LE0RF_1RD0LA_1RG1RE_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_13692_11 : ~halts (TM_from_str "1RB0LD_1LC---_0RF1LD_1LE1LF_1LC0LA_1RG1RA_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_0LF1RD_1RE1RF_1RC0RA_1LG1LA_1RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1;0;1] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13692_12 : ~halts (TM_from_str "1RB0LD_1LC---_0RF1RA_0RE0LD_1LF1RC_0LG0RD_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13692_13 : ~halts (TM_from_str "1RB0LD_1LC---_0RF1RA_0RG0LE_1RC0LC_1LG1RD_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13692_14 : ~halts (TM_from_str "1RB0LD_1LC---_0RG1RA_1RE0LE_0RF0LE_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
