(* SBC7_20187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20187_00 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD1RG_1LE0RE_0LB0LF_0RB0LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_0LD1LG_1RE0LE_0RB0RF_0LB0RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20187_01 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0RF_0LE0RA_1LF0LE_1RG1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD0LF_0RE0LA_1RF0RE_1LG1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20187_02 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0RF_0LE0RA_1LF0LE_1RG1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD0LF_0RE0LA_1RF0RE_1LG1RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20187_03 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0RF_1LG0LE_0RD1LB_0RA---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD0LF_1RG0RE_0LD1RB_0LA---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20187_04 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0RF_1LG0LE_1RA1LB_0RA---_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD0LF_1RG0RE_1LA1RB_0LA---_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20187_05 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0RF_1LG0LE_1RA1LB_0RA---_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD0LF_1RG0RE_1LA1RB_0LA---_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20187_06 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0RG_1LF0LE_1LB0RD_0RD1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD0LG_1RF0RE_1RB0LD_0LD1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20187_07 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD1RG_0LE0RA_1LF0LE_1RD1LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD1LG_0RE0LA_1RF0RE_1LD1RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_20187_08 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LD---_0RG0LB_1LF1LA_1RG1LG_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A G [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20187_09 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LD0LE_1RG1LC_0RA0LF_0RB---_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20187_10 : ~halts (TM_from_str "1RB1RD_1RC1LE_0RD1LF_0LE1RG_0LB0RC_1LE---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20187_11 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_0RE0LE_0RF1LF_1RA0LG_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20187_12 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_0RE0LE_0RF1LF_1RA0LG_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20187_13 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_0RE0LE_0RF1LF_1RA0LG_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20187_14 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA---_1LE0RE_0LF1RE_0LB1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
