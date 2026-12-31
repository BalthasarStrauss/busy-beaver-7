(* SBC7_14899.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14899) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14899_00 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LF_0RD0LE_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RF_0LD0RE_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14899_01 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1RC_1LF1LE_0RA0RF_1RE1RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14899_02 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1RC_1RA0LC_1RF0LC_1RD0RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_14899_03 : ~halts (TM_from_str "1RB0RE_1LC---_1LE0LD_1LC0LB_1RF1RG_0RD0RE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RE0RD_1RC0RB_1LF1LG_0LD0LE_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C A [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14899_04 : ~halts (TM_from_str "1RB0RE_1LC---_1LF0RD_0RE0LD_1LC1RG_1RA1RD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14899_05 : ~halts (TM_from_str "1RB0RE_1LC---_1LF0RD_0RE0LE_1LC1RG_1RA0RD_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14899_06 : ~halts (TM_from_str "1RB0RE_1LC---_1LF1RD_1RG0LE_0RC1LF_0LD0RA_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14899_07 : ~halts (TM_from_str "1RB0RE_1LC---_1LF1RD_1RG0LE_0RC1RF_0LD0RA_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14899_08 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1RD_0LE0LD_1RF1LB_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RG1LD_0RE0RD_1LF1RB_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14899_09 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LG_1RF0RE_1RC1RG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14899_10 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LG_1RF0RE_1RC1RG_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14899_11 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1RE0LD_1RF0LG_1LE0RC_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14899_12 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0RD_0RE0LE_1LF1RG_1LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14899_13 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1LD_0RE0LF_1RC1RF_0RG0LD_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14899_14 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1RD_0RE0LD_1LB1RF_0RG0RB_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
