(* SBC7_13331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13331_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_0LB0RF_1RB---_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13331_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_1LD0RF_0LD---_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13331_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_1LD0RF_0LD---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13331_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_1LD0RF_0LD---_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13331_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_1LD0RF_1RB---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13331_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_1LD0RF_1RB---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13331_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_1LD0RF_1RB---_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13331_07 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LD0RB_1RD1RE_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13331_08 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LD0RB_1RD1RE_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13331_09 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LD0RB_1RE1RF_1RD---_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13331_10 : ~halts (TM_from_str "1RB0LB_1LC1LD_0LE0RB_1LC---_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13331_11 : ~halts (TM_from_str "1RB0LB_1LC1LD_0RB1LC_0LE---_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13331_12 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RF1RA_0LE---_1LF0RB_0LB0RG_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_1LF1LA_0RE---_1RF0LB_0RB0LG_0LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13331_13 : ~halts (TM_from_str "1RB0LB_1LC1LE_0LD0LC_0RE0LB_1LF---_1RG0RD_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_0RD0RC_0LE0RB_1RF---_1LG0LD_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13331_14 : ~halts (TM_from_str "1RB0LB_1LC1LE_0LD1LC_1RA1RF_---1RD_0RA0RG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
