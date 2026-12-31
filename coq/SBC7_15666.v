(* SBC7_15666.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15666) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15666_00 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD---_1LF0RE_0LA0RD_0LE1RB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD---_1RF0LE_0RA0LD_0RE1LB_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15666_01 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15666_02 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RF_0LF1RE_0LF0LE_1LA0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LF_0RF1LE_0RF0RE_1RA0LD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15666_03 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD1LF_0LA0LE_0RA1LD_0LA0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD1RF_0RA0RE_0LA1RD_0RA0LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15666_04 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD1LF_0RC0LE_0RA1LD_0LA0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD1RF_0LC0RE_0LA1RD_0RA0LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15666_05 : ~halts (TM_from_str "1RB1LD_0LB0RC_0RD1LE_1LE1RG_0LF0RB_0LG---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15666_06 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1RE_0LE1RB_1RF0LA_0RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15666_07 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1RE_0LE1RG_1RF0LA_0RC0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15666_08 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1RE_1RA0LE_0RF0LA_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15666_09 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD1LD_0LE0RF_1LC0LE_1RA0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB0LC_1LD1RD_0RE0LF_1RC0RE_1LA0LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15666_10 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD---_0LE0RG_0RF0LG_1LG---_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD---_0RE0LG_0LF0RG_1RG---_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15666_11 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD---_0LE1RE_0RF0LG_1LG0RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD---_0RE1LE_0LF0RG_1RG0LG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15666_12 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD---_0LE1RE_0RF0LG_1LG1RC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD---_0RE1LE_0LF0RG_1RG1LC_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15666_13 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD---_1LE0RE_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD---_1RE0LE_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15666_14 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD---_1LE0RF_0LA0LG_0LA0RG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD---_1RE0LF_0RA0RG_0RA0LG_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
