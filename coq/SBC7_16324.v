(* SBC7_16324.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16324) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16324_00 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0LC_1LE1RG_0LB0RG_1LB---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16324_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LF_0LG1LE_0LC0LA_0RF1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RF_0RG1RE_0RC0RA_0LF1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16324_02 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LF_0RF0LA_0RE0LC_1RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16324_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LF_1LF1LE_0LG0LA_0RF1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RF_1RF1RE_0RG0RA_0LF1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16324_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LF_1LG1LE_0LC0LA_0RF1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RF_1RG1RE_0RC0RA_0LF1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_16324_05 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_---0LA_0RE0LF_0LG---_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_16324_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0LA0LA_0RE0LF_0LG---_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_16324_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0RG0LA_0RE0LF_0LG---_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16324_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1RD1RA_0RB0LA_0LG---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16324_09 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1RG0LA_0RB0LA_0LG---_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16324_10 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1RG1RA_0RB0LA_0LG---_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16324_11 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1LB_1LA---_1LG1LF_1RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1RB_1RA---_1RG1RF_1LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16324_12 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1LC_0LC0RA_0LC0LG_0RD1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16324_13 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_1RE1LD_0LF0RA_1RA1LD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16324_14 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_1RE1LD_0LF0RA_1RA1LD_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
