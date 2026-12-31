(* SBC7_16255.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16255) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16255_00 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LD0LG_1LE0RE_1RF0LC_0RA0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1RC_1RD0RG_1RE0LE_1LF0RC_0LA0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16255_01 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LD0RA_1LE0LG_1RF0LC_0RE0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1RC_1RD0LA_1RE0RG_1LF0RC_0LE0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16255_02 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LD1LG_1LE1LF_1RE0RA_---0LC_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1RC_1RD1RG_1RE1RF_1LE0LA_---0RC_0LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16255_03 : ~halts (TM_from_str "1RB1LE_1LB1RC_0LA0RD_1LC1RB_0LF1LG_0RD0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_0RA0LD_1RC1LB_0RF1RG_0LD0RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_16255_04 : ~halts (TM_from_str "1RB1LE_1LB1RC_0RG0RD_1RE1RB_1LF0RB_1LA0LF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16255_05 : ~halts (TM_from_str "1RB1LE_1LB1RC_1LD0RC_0LE1LF_0RG1LF_0LA---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_1RD0LC_0RE1RF_0LG1RF_0RA---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16255_06 : ~halts (TM_from_str "1RB1LE_1LB1RC_1LD0RC_0LE1RA_0RG1LF_0LA---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_1RD0LC_0RE1LA_0LG1RF_0RA---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16255_07 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_---0RE_0LF1RG_0RB0LC_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0RA1LD_---0LE_0RF1LG_0LB0RC_0LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16255_08 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_---0RE_0LF1RG_0RB0LC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0RA1LD_---0LE_0RF1LG_0LB0RC_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16255_09 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_---0RE_0LF1RG_0RG0LC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0RA1LD_---0LE_0RF1LG_0LG0RC_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16255_10 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_0LE0RE_0LF0RC_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0RA1LD_0RE0LE_0RF0LC_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16255_11 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_0RG0RE_0LF0RC_0RB0LC_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0RA1LD_0LG0LE_0RF0LC_0LB0RC_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16255_12 : ~halts (TM_from_str "1RB1LE_1LC---_0LG1RD_---0RE_1LF0RF_0LA0RG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0RG1LD_---0LE_1RF0LF_0RA0LG_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16255_13 : ~halts (TM_from_str "1RB1LE_1LC---_0RA0RD_1LF0LE_1LD0RG_0RG0LE_1RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16255_14 : ~halts (TM_from_str "1RB1LE_1LC---_0RA0RD_1LF0LE_1LD0RG_1RA0LE_1RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
