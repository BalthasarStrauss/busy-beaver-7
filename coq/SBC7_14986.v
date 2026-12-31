(* SBC7_14986.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14986) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14986_00 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LB_1LE0LG_1LC1RA_0RD0RB_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14986_01 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LE_0RE0LG_1RF1RB_1LD0LA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14986_02 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LE_0RE0LA_1LF0LB_0RG0LG_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1LD1RE_0LE0RA_1RF0RB_0LG0RG_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14986_03 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LE_0RE0LG_1LF1LG_0LC0LB_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1LD1RE_0LE0RG_1RF1RG_0RC0RB_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14986_04 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LE_1LC0RG_1LF1LA_0LD0LE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1LD1RE_1RC0LG_1RF1RA_0RD0RE_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14986_05 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RD_1LE0LG_1LC1RA_0RD0RB_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14986_06 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RE_1LC1LE_1RG0LA_0LD0RB_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14986_07 : ~halts (TM_from_str "1RB0RF_0RC0LA_0LD1LA_1RE0LG_1LE0LF_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_0RD1RA_1LE0RG_1RE0RF_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14986_08 : ~halts (TM_from_str "1RB0RF_0RC0LA_0LD1LF_1RE0LG_1LE0LF_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_0RD1RF_1LE0RG_1RE0RF_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_14986_09 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LC1LD_0LE0LB_1RA0LG_0RE---_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_1RC1RD_0RE0RB_1LA0RG_0LE---_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14986_10 : ~halts (TM_from_str "1RB0RF_0RC0LB_0LD1LE_1LB1RF_1RD0RG_1LA1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14986_11 : ~halts (TM_from_str "1RB0RF_0RC0LB_0LD1RE_0LE---_0RA1LF_1LG0LA_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_0RD1LE_0RE---_0LA1RF_1RG0RA_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14986_12 : ~halts (TM_from_str "1RB0RF_0RC0LB_0LD1RG_1LE0RB_1RC1LF_0RB1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14986_13 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RG_0LE0RB_1RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14986_14 : ~halts (TM_from_str "1RB0RF_0RC0LB_1RD1RB_1LE0RG_1RE0LF_0RD1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
