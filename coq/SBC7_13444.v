(* SBC7_13444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13444_00 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LA_1LE0RD_1LF1RG_1RE0LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13444_01 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LA_1LE1LE_1LF1RG_1RE0RD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13444_02 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LA_1LE1RG_1LF1LC_1RD0RA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13444_03 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LA_1LE1RG_1LF1RG_1RD0RA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13444_04 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LC_0LE1LD_1RE1RF_1RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13444_05 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LD_1LE0LC_1LF1RG_1RE0RA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13444_06 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LD_1LE0LC_1LF1RG_1RE0RD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13444_07 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LE_0LE0RF_1RF1RA_0RG1LA_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_13444_08 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RF_1LE0RG_1LF1LC_1RG0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_13444_09 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RF_1LE0RG_1RF1LC_1RG0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13444_10 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RG_0LE0LF_1RF1LC_0RC1LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0LG_0RE0RF_1LF1RC_0LC1RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13444_11 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RG_0LE1LD_1RE1RF_0RA0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13444_12 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RG_1RD1RE_1RF1RG_0RA0RE_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13444_13 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LC_0LE0RC_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13444_14 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LE_0LE0LA_1RE0RF_1LD1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
