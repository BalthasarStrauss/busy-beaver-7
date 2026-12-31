(* SBC7_15828.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15828) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15828_00 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1RF1LE_0RC0LG_0LC0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1LF1RE_0LC0RG_0RC0LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15828_01 : ~halts (TM_from_str "1RB1LD_1RC1RC_0LD---_1LE0LA_1RF0RA_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15828_02 : ~halts (TM_from_str "1RB1LD_1RC1RC_0LD---_1LE0LA_1RF0RA_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15828_03 : ~halts (TM_from_str "1RB1LD_1RC1RC_0RD---_1LE0RF_0LF1RG_1LA0RE_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LC_0LD---_1RE0LF_0RF1LG_1RA0LE_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_15828_04 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RE_1LE0LE_1RF0LC_0LG1RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_15828_05 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RE_1LE0LE_1RF0LC_1RB1RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=11100 d1=11110 d1a=- *)
Lemma sbc7_15828_06 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LD1RG_0RE0LA_0RB1RF_1LG---_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [0;1;0;0] [0] [1;1;1;0;0] [1;1;1;1;0] [0;1;1;0;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15828_07 : ~halts (TM_from_str "1RB1LD_1RC1RD_0RD---_1LE1RG_0LB0RF_0RC0LD_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_15828_08 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA---_0LF0RE_0RB0RD_1LG0LD_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA---_0RF0LE_0LB0LD_1RG0RD_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15828_09 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0LE_0LF0LA_0RE1RB_0LC0LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0RE_0RF0RA_0LE1LB_0RC0RG_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15828_10 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0LE_0LF0LA_0RE1RB_0LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0RE_0RF0RA_0LE1LB_0RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15828_11 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0LE_0LF0LA_1LG1RB_0LC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0RE_0RF0RA_1RG1LB_0RC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15828_12 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA---_0LF1LA_0RG0RB_0LA1RA_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15828_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_0LC1LA_0RF0RB_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15828_14 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LC0LA_1RF1RG_1LD0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
