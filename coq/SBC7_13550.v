(* SBC7_13550.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13550) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13550_00 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG1RD_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13550_01 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_1RD1RE_0RG1LF_0RA0LE_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13550_02 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_1RD1RE_0RG1LF_0RA0LE_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_13550_03 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1RC0LE_1LC0LD_1LG0RB_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_1LC0RE_1RC0RD_1RG0LB_1LG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_13550_04 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1RC0LE_1LC0LD_1LG0RD_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_1LC0RE_1RC0RD_1RG0LD_1LG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13550_05 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1RG1LE_0RA1RC_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13550_06 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1RG1LE_0RA1RC_0RG0LC_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13550_07 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1RG1LE_0RA1RC_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13550_08 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1RG1LE_0RA1RC_0RG1LE_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13550_09 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1RG1LE_0RA1RC_0RG1LE_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_13550_10 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LC_1LE0LC_1RF0LA_1RG0RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13550_11 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LE_1RF0LC_0RA1RG_1RE1RF_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13550_12 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LE_1RF0LC_0RA1RG_1RE1RF_1LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13550_13 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RF_0LE1LD_1RE1RF_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13550_14 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RG_0LE1LD_1RF1RG_1RC0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
