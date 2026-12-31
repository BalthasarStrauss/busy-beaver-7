(* SBC7_17970.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17970) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17970_00 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB0RE_0LF0RE_0RC0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB0LE_0RF0LE_0LC0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17970_01 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE0RA_1LA0LG_0LA1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE0LA_1RA0RG_0RA1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17970_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE0RB_1LA0LG_---1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE0LB_1RA0RG_---1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17970_03 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE0RF_1LA0LG_1LC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE0LF_1RA0RG_1RC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17970_04 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE1LF_1LA0LG_0RB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE1RF_1RA0RG_0LB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17970_05 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE1LG_1LA0LF_0LA1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE1RG_1RA0RF_0RA1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17970_06 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE1RF_1LA0LG_0LB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE1LF_1RA0RG_0RB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17970_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RA1LD_1LE0RF_1LA0LG_0LC1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_0LA1RD_1RE0LF_1RA0RG_0RC1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17970_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC0RE_0LF1RE_0RA0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC0LE_0RF1LE_0LA0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17970_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC0RE_0LF1RE_0RA1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC0LE_0RF1LE_0LA1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17970_10 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC0RE_0RF0LF_1RG1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC0LE_0LF0RF_1LG1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17970_11 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1LE_0RF---_1RF0RG_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1RE_0LF---_1LF0LG_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17970_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LF0RE_1LG0RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RF0LE_1RG0LA_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17970_13 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LF0RE_1LG0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RF0LE_1RG0LA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17970_14 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LF0RF_1RB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RF0LF_1LB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
