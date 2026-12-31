(* SBC7_14076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14076_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1LE_1LB0LB_0LD1LA_1LC0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1RE_1RB0RB_0RD1RA_1RC0LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14076_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RG_1LE---_1LA1RE_1LB1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14076_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RF1RE_1LA0LD_1RG0RF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14076_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RG1LA_0LB1LC_1LE0RD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0LG1RA_0RB1RC_1RE0LD_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14076_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RG1LA_0RF0LB_1RA1RD_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14076_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RG1LA_0RF1LG_1RA1RD_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14076_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1LA0RE_0RF1LD_1RA1RG_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14076_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LB_0RG0LA_1RC1RG_1RD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14076_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0LE0LA_1LB0LE_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14076_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14076_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0LE0LE_1LB0LE_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_14076_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0LF0LA_0RD0RC_0LG---_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14076_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RG0LA_1LA1RD_0LA---_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14076_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RB0LA_1LD1RG_1RC---_1LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14076_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
