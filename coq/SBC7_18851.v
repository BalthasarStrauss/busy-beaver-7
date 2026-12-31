(* SBC7_18851.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18851) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18851_00 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD0RA_0RE0LF_1LC---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18851_01 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD0RA_0RE0LF_1LF---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18851_02 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18851_03 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18851_04 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD0RA_1RE0LF_0LF---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18851_05 : ~halts (TM_from_str "1RB0RB_0LC---_0LD1RD_0RE1RF_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18851_06 : ~halts (TM_from_str "1RB0RB_0LC---_0RD0LD_0RE1LF_1LF1RG_0LG0RA_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18851_07 : ~halts (TM_from_str "1RB0RB_0LC---_0RF1LD_0LE0RA_1RF0LF_0RG1RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18851_08 : ~halts (TM_from_str "1RB0RB_0LC---_1LD0RD_0LE0LG_1RF1LC_0RC1RA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_1RD0LD_0RE0RG_1LF1RC_0LC1LA_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18851_09 : ~halts (TM_from_str "1RB0RB_0LC---_1RD1LD_0RE0LD_1LB1RF_1LE1RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18851_10 : ~halts (TM_from_str "1RB0RB_0LC---_1RD1LD_0RE0LD_1LB1RF_1RG0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18851_11 : ~halts (TM_from_str "1RB0RB_0LC---_1RD1LD_0RE0LD_1LB1RF_1RG0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18851_12 : ~halts (TM_from_str "1RB0RB_0LC---_1RD1LD_0RE0LD_1LB1RF_1RG1RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18851_13 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RD1LB_0RE0LA_1RA1RF_0RG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18851_14 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RD1LB_0RE0LA_1RA1RF_0RG---_1LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
