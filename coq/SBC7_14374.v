(* SBC7_14374.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14374) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14374_00 : ~halts (TM_from_str "1RB0LG_1LC---_1RB0LD_1RE0LA_0RF0RG_0LA1RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14374_01 : ~halts (TM_from_str "1RB0LG_1LC---_1RB0LD_1RE0LA_0RF0RG_0LC1RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14374_02 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LC1RB_0LC1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14374_03 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LC1RB_0LF1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14374_04 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LC1RB_1RB1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14374_05 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LC1RB_1RD1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14374_06 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LC1RD_0LC1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14374_07 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LC1RD_0LF1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14374_08 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LC1RD_1LD1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14374_09 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LC1RD_1RB1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14374_10 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LC1RD_1RD1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14374_11 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14374_12 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1RE0LA_0RF0RG_0LA1RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14374_13 : ~halts (TM_from_str "1RB0LG_1LC---_1RF0LD_1LE1RD_0RF0RA_1RG1RF_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14374_14 : ~halts (TM_from_str "1RB0LG_1LC---_1RG0LD_0LE0RC_1RF0LB_0LD1LA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LG0RD_0RE0LC_1LF0RB_0RD1RA_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
