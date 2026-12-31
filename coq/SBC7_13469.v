(* SBC7_13469.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13469) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13469_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LA_1LB0LG_0LG0RF_0RD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RA_1RB0RG_0RG0LF_0LD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13469_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RB0LB_1RF1RA_0RG0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13469_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RB0LB_1RF1RA_1RG0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13469_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RB0LG_1RF1RA_0LC0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;1] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13469_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RB0LG_1RF1RA_0LE0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13469_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RB0LG_1RF1RA_1LE0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;1] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13469_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RB0LG_1RF1RA_1RG0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13469_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LF_0RF0RA_0LA0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LC0RF_0LF0LA_0RA0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13469_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LF_1RB0RA_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LC0RF_1LB0LA_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13469_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LF_1RB0RA_0LG---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LC0RF_1LB0LA_0RG---_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13469_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LF_1RB1RA_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LC0RF_1LB1LA_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13469_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LF_1RB1RE_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LC0RF_1LB1LE_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13469_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LG_0LF0RA_1LF1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LC0RG_0RF0LA_1RF1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13469_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LG_0LF0RA_1LG---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LC0RG_0RF0LA_1RG---_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13469_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LG_1LA0RF_1RE0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LC0RG_1RA0LF_1LE0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
