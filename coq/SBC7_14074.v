(* SBC7_14074.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14074) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14074_00 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD---_0LG0RA_1LF1RD_1LA0LF_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD---_0RG0LA_1RF1LD_1RA0RF_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14074_01 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD---_1RE0RA_1LF0RG_1LA0LF_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD---_1LE0LA_1RF0LG_1RA0RF_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14074_02 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0LB0LA_0LF1RG_0RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14074_03 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD0LG_1LF1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14074_04 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD0RG_1LF1RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14074_05 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD0RG_1LF1RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14074_06 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD0RG_1LG1RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14074_07 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_1LA1LB_0RG0LF_0LD1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LA_1RA1RB_0LG0RF_0RD1LB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14074_08 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RB_1RB1LE_0LF0RD_1LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LB_1LB1RE_0RF0LD_1RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14074_09 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1LF_1LA1LD_1RB0LF_0RD0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD1RF_1RA1RD_1LB0RF_0LD0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14074_10 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1LG_0LC0RA_1LF1RD_1LA0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD1RG_0RC0LA_1RF1LD_1RA0RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14074_11 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1RA_0LF0LA_0RC1LD_0LG---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14074_12 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD---_1LA0RF_0LA1RD_0RG0RE_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14074_13 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD---_1LA0RF_0LA1RD_0RG0RE_1LD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14074_14 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD---_1LA0RF_0LA1RD_0RG0RE_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
