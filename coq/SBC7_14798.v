(* SBC7_14798.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14798) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14798_00 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD1LC_1RA1RE_0RF0RA_1RG0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14798_01 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD1LC_1RA1RE_1RF0RA_0LC0RG_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14798_02 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD1LC_1RG1RE_0RF0RA_1LC0LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14798_03 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD1LC_1RG1RE_1RF0RA_0LC0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14798_04 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA1LF_---1RE_0RF0RA_0LG0RC_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_14798_05 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1LE_1RA0LC_0RF0LG_---1LD_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1RE_1LA0RC_0LF0RG_---1RD_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D F [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_14798_06 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1LE_1RA0LC_1RA0LF_1LG1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1RE_1LA0RC_1LA0RF_1RG1RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_14798_07 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1LE_1RA0LC_1RA0LF_1LG1LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1RE_1LA0RC_1LA0RF_1RG1RC_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14798_08 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD0RA_0LE0RC_0RA0LF_1LD1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14798_09 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LC1LD_0LF1LE_0RE0LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14798_10 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14798_11 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14798_12 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14798_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RD1LE_1LA0LC_0RG0RB_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14798_14 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RD1LE_1LA0LC_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
