(* SBC7_14602.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14602) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14602_00 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0RD_1RE1RA_0RF---_1LA1LC_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14602_01 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0RD_1RE1RA_0RF---_1LG1LC_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14602_02 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0RD_1RE1RA_1RF---_0LG1RA_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14602_03 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0RF_1LE0RC_1LB1LD_1RB0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0LF_1RE0LC_1RB1RD_1LB0RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14602_04 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LA_1LE0RG_1RB0LF_1LC---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RA_1RE0LG_1LB0RF_1RC---_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14602_05 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LC_1LE0RC_---1LF_1RE1LB_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RC_1RE0LC_---1RF_1LE1RB_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14602_06 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_1LE0RG_1RB0LF_1LC---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_1RE0LG_1LB0RF_1RC---_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14602_07 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1RG_0RE1RD_1LF1LB_0LC---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1LG_0LE1LD_1RF1RB_0RC---_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14602_08 : ~halts (TM_from_str "1RB0RC_0LA0RA_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14602_09 : ~halts (TM_from_str "1RB0RC_0LA0RA_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_14602_10 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD0RD_1LE1LA_0LF0LD_1LG1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD0LD_1RE1RA_0RF0RD_1RG1RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14602_11 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD1RD_1RE0RA_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14602_12 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD1RF_0LE0RG_0LF0RC_1RF1RD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14602_13 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD1RF_0LE0RG_0LF1RB_1RF1RD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14602_14 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD1RF_0LE1RG_0LF0RB_1RF1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
