(* SBC7_17953.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17953) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_17953_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LC_0LB1LF_0RF1RG_1RC0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RC_0RB1RF_0LF1LG_1LC0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_17953_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LC_0LB1LG_0RF1RF_1RC0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RC_0RB1RG_0LF1LF_1LC0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_17953_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LC_0LB1LG_0RF1RF_1RC0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RC_0RB1RG_0LF1LF_1LC0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17953_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_0LB---_0RF1LA_1LG0RA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_0RB---_0LF1RA_1RG0LA_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17953_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_0LB---_0RF1LA_1LG0RA_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_0RB---_0LF1RA_1RG0LA_1RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17953_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1RB0LE_1LC1RF_0LF0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1LB0RE_1RC1LF_0RF0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17953_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1RB0LE_1LC1RF_0LF0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1LB0RE_1RC1LF_0RF0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17953_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RG_1RB0LE_1LC1RF_0LF0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LG_1LB0RE_1RC1LF_0RF0LD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17953_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RG_0RE1LF_1LA0RB_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1LG_0LE1RF_1RA0LB_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17953_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0RA_0RE0LG_1RA1LB_1LE0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0LA_0LE0RG_1LA1RB_1RE0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17953_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LE_0RE0LG_0RB1LB_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RE_0LE0RG_0LB1RB_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17953_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LE_0RE0LG_0RF1LB_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RE_0LE0RG_0LF1RB_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17953_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LE_0RE0LG_1RE1LB_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RE_0LE0RG_1LE1RB_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17953_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LE_1RC0LG_0RB1LA_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RE_1LC0RG_0LB1RA_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17953_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE0LE_0LA1LB_1RB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE0RE_0RA1RB_1LB0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
