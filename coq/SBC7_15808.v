(* SBC7_15808.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15808) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15808_00 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RF0LF_1RB1LG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15808_01 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0RF_1RE0LD_0LA0RB_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_15808_02 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD1RE_0LG0LE_0RF1LF_0LA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=00 d1=11 d1a=1 *)
Lemma sbc7_15808_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA---_0LF1LA_1LG0RB_1RA0LB_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [1] [0] [0;0] [1;1] [1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15808_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA1LB_0LG1LA_---1RF_0RC0LA_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_0RA1RB_0RG1RA_---1LF_0LC0RA_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15808_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LD0RF_1RA1LA_1RB0LC_1RG1LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [1] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15808_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LD0RF_1RA1LA_1RB0LC_1RG1LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [1] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1010 d1a=1 *)
Lemma sbc7_15808_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_1RF0LE_1RD0RG_0LF1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_1LF0RE_1LD0LG_0RF1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D A [1] [1] [0] [1] [1;0;0;1] [1;0;1;0] [0;1;0;0] [1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15808_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_0LF1RB_0RF0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_0RF1LB_0LF0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15808_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_0LF1RB_0RF1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_0RF1LB_0LF1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15808_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_0LF1RB_1RG---_1LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_0RF1LB_1LG---_1RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15808_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_1LF1RB_0RF1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_1RF1LB_0LF1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15808_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_1LF1RB_0RG---_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_1RF1LB_0LG---_0LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15808_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_1LF1RB_0RG---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_1RF1LB_0LG---_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15808_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_1LF1RB_1RF1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_1RF1LB_1LF1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
