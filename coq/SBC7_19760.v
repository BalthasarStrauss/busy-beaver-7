(* SBC7_19760.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19760) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19760_00 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RD1LC_1LA0RC_1LF0LG_0LD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB0LC_1LD1RC_1RA0LC_1RF0RG_0RD0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19760_01 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RD1LC_1LA0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB0LC_1LD1RC_1RA0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19760_02 : ~halts (TM_from_str "1RB1LE_1LB1LC_0LD0RA_1LE0LG_1RF1LF_0LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1RC_0RD0LA_1RE0RG_1LF1RF_0RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19760_03 : ~halts (TM_from_str "1RB1LE_1LB1LC_0LD0RA_1LE0LG_1RF1LF_0LC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1RC_0RD0LA_1RE0RG_1LF1RF_0RC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19760_04 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LA0RD_1RC1LD_1LF0LG_0LC0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1RC_1RA0LD_1LC1RD_1RF0RG_0RC0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19760_05 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LA0RD_1RC1LD_1LF1LG_0LC0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1RC_1RA0LD_1LC1RD_1RF1RG_0RC0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_19760_06 : ~halts (TM_from_str "1RB1LE_1LB1RC_0RD0RB_1RE1RA_0LA1RF_0RG0LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19760_07 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_0RE0LC_0LF0RC_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0RA1LD_0LE0RC_0RF0LC_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19760_08 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_0RE0RE_0LF0RC_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0RA1LD_0LE0LE_0RF0LC_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19760_09 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_0RG0RE_0LF1LD_0RB0LC_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0RA1LD_0LG0LE_0RF1RD_0LB0RC_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19760_10 : ~halts (TM_from_str "1RB1LE_1LC---_0LE0RD_0RF0LB_1RF1LC_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19760_11 : ~halts (TM_from_str "1RB1LE_1LC---_0RC0RD_1RG0LE_1RF1LD_0LA1RD_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19760_12 : ~halts (TM_from_str "1RB1LE_1LC---_1RA0RD_1RC0RE_0LF1RC_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19760_13 : ~halts (TM_from_str "1RB1LE_1LC---_1RA1RD_0RE0LE_0RF1LF_1RC0LG_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19760_14 : ~halts (TM_from_str "1RB1LE_1LC---_1RA1RD_0RE0LE_0RF1LF_1RC0LG_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
