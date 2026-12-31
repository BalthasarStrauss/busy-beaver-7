(* SBC7_13999.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13999) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13999_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LG_1LA---_1LA1RD_1RG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13999_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LG_1LA---_1LA1RE_1RG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13999_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LG_1LA0RB_0LD1RD_1RC0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13999_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RD_0LA1RG_1LA1RE_1RG---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13999_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LE_0LC---_1LA1RG_0LC0RA_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13999_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LE_0LC---_1LA1RG_0LC0RA_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13999_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LE_0LC---_1LA1RG_0LC0RA_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13999_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LE_0LC---_1LA1RG_0LC0RA_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13999_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LF_0RE0RG_1LB1RC_0LC0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_13999_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LF_1LA1RB_1LC1RB_0LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1RF_1RA1LB_1RC1LB_0RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13999_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LG_1LA0RB_0LD1RD_1RC0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_13999_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RE_1LE0RB_1LF0RA_0RC0LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13999_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RG_1LA0RB_0LD1RD_1RC0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13999_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RG_1LA0RC_1LA1RD_1RD---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13999_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RG_1LA0RC_1LA1RE_1RD---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
