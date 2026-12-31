(* SBC7_17952.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17952) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17952_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RA_1RB0LA_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LA_1LB0RA_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17952_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RA_1RB0LE_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LA_1LB0RE_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17952_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RE_1RB0LA_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LE_1LB0RA_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17952_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RE_1RB0LE_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LE_1LB0RE_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17952_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_1RF0LA_1LA---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_1LF0RA_1RA---_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17952_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_1RF0LE_1LA---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_1LF0RE_1RA---_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_17952_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_0LB1LF_0RF1RF_1RG0RA_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD---_0RB1RF_0LF1LF_1LG0LA_1RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17952_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LA_1LB1RG_1RG0RF_---0RA_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RA_1RB1LG_1LG0LF_---0LA_0RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17952_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LA_1LB1RG_1RG0RF_---0RG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RA_1RB1LG_1LG0LF_---0LG_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17952_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LA_1LB1RG_1RG0RF_---0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RA_1RB1LG_1LG0LF_---0LG_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [1] [0] [1] [0] [0;0;0;1] [0;1;0;1] [1;0;1;1] [0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17952_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LC_1RB0LE_1LC1RF_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RC_1LB0RE_1RC1LF_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17952_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1RB0LE_1LC1RF_0LF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1LB0RE_1RC1LF_0RF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17952_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1RB0LE_1LC1RF_0LF0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1LB0RE_1RC1LF_0RF0LD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17952_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RG_1RB0LE_1LC1RF_0LF0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LG_1LB0RE_1RC1LF_0RF0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17952_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RG_1RB0LE_1LC1RF_0LF0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LG_1LB0RE_1RC1LF_0RF0LD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
