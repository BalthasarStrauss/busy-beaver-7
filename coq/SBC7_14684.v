(* SBC7_14684.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14684) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14684_00 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LE0RD_0RF0LB_1RD1RB_1LC1RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14684_01 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LF0LD_0LE---_0RB1RE_1RA1LA_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14684_02 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LF0LD_0LE---_0RB1RE_1RA1LA_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14684_03 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LF0LD_0LE---_0RB1RE_1RA1LA_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14684_04 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LF0LD_0LE---_0RB1RE_1RA1LA_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14684_05 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LF0RD_0RB0LE_0RB---_1RE0LD_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14684_06 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LG1LD_1RE1RF_1RA0LF_---1LC_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14684_07 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_1RF1LE_0LD0LE_0RB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14684_08 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RE1RD_1LF0RE_0RB0LD_1RB1LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14684_09 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RB0LD_0RE0LE_1LF1RB_1LA---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14684_10 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RB0LD_0RE1LE_1LF0LD_1LA---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14684_11 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RB0LD_1RE0LE_1LF1RB_---1LA_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14684_12 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0LG_1LF0RE_1RD1LE_0RD1LG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0RD0RG_1RF0LE_1LD1RE_0LD1RG_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14684_13 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RG_0LG1LE_0LF0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14684_14 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RG_0LG1LE_0LF0RD_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
