(* SBC7_17409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17409_00 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LE0RD_0LA0RB_1LF---_1RC0LD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RE0LD_0RA0LB_1RF---_1LC0RD_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17409_01 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RF1RD_0RG0LA_1LB1LC_0RE0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LF1LD_0LG0RA_1RB1RC_0LE0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17409_02 : ~halts (TM_from_str "1RB0LE_1LC1LE_1RE1RD_0RC1LA_0LF0RE_1LD1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_1LE1LD_0LC1RA_0RF0LE_1RD1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17409_03 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LE1RD_---0RB_1LD1LF_0LG0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RE1LD_---0LB_1RD1RF_0RG0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17409_04 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LE1RD_---0RB_1LG1LF_0LG0LA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RE1LD_---0LB_1RG1RF_0RG0RA_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17409_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0LD0RE_1RA0LF_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0RD0LE_1LA0RF_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17409_06 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RA0LD_1LA1RC_0LC1LF_1RF0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0LA0RD_1RA1LC_0RC1RF_1LF0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17409_07 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RA_1LA0RG_1LB1LF_1RC0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LA_1RA0LG_1RB1RF_1LC0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17409_08 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD---_1LA1LD_1LD1RF_1LF0RG_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD---_1RA1RD_1RD1LF_1RF0LG_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17409_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RC_0LF1LE_0LG0LD_0RA---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LC_0RF1RE_0RG0RD_0LA---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17409_10 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_0LF1LB_1LC0LB_0LG---_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD0LD_0RF1RB_1RC0RB_0RG---_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_17409_11 : ~halts (TM_from_str "1RB0LE_1RC1LC_0LD1RF_---1LA_0LB0LG_1RG0RA_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RC_0RD1LF_---1RA_0RB0RG_1LG0LA_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [1] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17409_12 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD0RB_1LA0RB_0LA0LF_1LG1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RC_1LD0LB_1RA0LB_0RA0RF_1RG1RB_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17409_13 : ~halts (TM_from_str "1RB0LF_0LC0LF_---0RD_1RE0LG_1LB1RB_1LD0RE_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_---0LD_1LE0RG_1RB1LB_1RD0LE_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17409_14 : ~halts (TM_from_str "1RB0LF_0LC0LF_1LD0RC_0LE---_1RA1LG_0LE0RE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_1RD0LC_0RE---_1LA1RG_0RE0LE_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
