(* SBC7_15391.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15391) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_15391_00 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD1RF_0LE0RG_1RA0RB_0RD0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15391_01 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RD1LC_1LB0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1LD1RC_1RB0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15391_02 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RA0LD_1RE0RB_1LD1RG_1LD---_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15391_03 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LB_---0RE_0RF1RE_0RG0RC_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RB_---0LE_0LF1LE_0LG0LC_1RG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_15391_04 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LB_0LF0RE_0RC1LC_---0RG_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RB_0RF0LE_0LC1RC_---0LG_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15391_05 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LB_1LB0RE_0RC1LC_1LG0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RB_1RB0LE_0LC1RC_1RG0RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15391_06 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LB_1LB0RE_0RC1LC_1LG0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RB_1RB0LE_0LC1RC_1RG0LC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_15391_07 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LG_---0RE_0RF1RF_1RG0RC_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RG_---0LE_0LF1LF_1LG0LC_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15391_08 : ~halts (TM_from_str "1RB1LC_0LA1LG_0LD---_1RE1LF_0RF1LD_1LA0RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0RD---_1LE1RF_0LF1RD_1RA0LG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_15391_09 : ~halts (TM_from_str "1RB1LC_0LA1LG_0LD0LE_1RE1LF_0RF---_1LB0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0RD0RE_1LE1RF_0LF---_1RB0LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_15391_10 : ~halts (TM_from_str "1RB1LC_0LA1LG_0LD0RG_1RE1LF_0RF---_1LB0RC_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0RD0LG_1LE1RF_0LF---_1RB0LC_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15391_11 : ~halts (TM_from_str "1RB1LC_0LA1LG_0LD0RG_1RE1LF_0RF---_1LB0RC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0RD0LG_1LE1RF_0LF---_1RB0LC_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15391_12 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RD---_1LF0RE_1RD1RB_1LB1LF_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0LD---_1RF0LE_1LD1LB_1RB1RF_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15391_13 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RD---_1LG0RE_0LF0RB_1RC1LD_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0LD---_1RG0LE_0RF0LB_1LC1RD_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15391_14 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RD---_1RF0RE_1RD0LF_1LB1RF_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0LD---_1LF0LE_1LD0RF_1RB1LF_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
