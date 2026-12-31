(* SBC7_20229.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20229) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20229_00 : ~halts (TM_from_str "1RB1RE_1LB0RC_1RA0LD_1LC1RD_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20229_01 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0RA_1RC1LE_0LF0RA_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0LA_1LC1RE_0RF0LA_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20229_02 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0RA_1RC1LE_0LF0RA_1LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0LA_1LC1RE_0RF0LA_1RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20229_03 : ~halts (TM_from_str "1RB1RE_1LB1RC_1LD1LC_0LE0LG_0RF0LG_1RA---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1LC_1RD1RC_0RE0RG_0LF0RG_1LA---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_20229_04 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RE1LD_0LF0LC_1LA0RB_---0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1LC_1LE1RD_0RF0RC_1RA0LB_---0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20229_05 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RF0RD_0LE---_0RC0LG_1LE1RE_1LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20229_06 : ~halts (TM_from_str "1RB1RE_1LC---_0LB1RD_1RA1LD_0RG0RF_0RE1RE_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_20229_07 : ~halts (TM_from_str "1RB1RE_1LC---_0LG0LD_1LE0LC_1LF0RF_0RA0RD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0RG0RD_1RE0RC_1RF0LF_0LA0LD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F G [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20229_08 : ~halts (TM_from_str "1RB1RE_1LC---_0LG1RD_1LF1RE_0RF0RG_0LC0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20229_09 : ~halts (TM_from_str "1RB1RE_1LC---_0RE1LD_1RA1RE_1RG0LF_1LE1LG_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20229_10 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LD_1LE1LC_1LF0RA_0LG1RF_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RD_1RE1RC_1RF0LA_0RG1LF_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20229_11 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LD_1LE1LC_1LF0RA_1LG1RF_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RD_1RE1RC_1RF0LA_1RG1LF_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20229_12 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RD_0LE0LE_1RF1LC_1RG0RF_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20229_13 : ~halts (TM_from_str "1RB1RE_1LC---_1LE0RD_1LG1LC_0LF0RG_1LD0LE_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RE0LD_1RG1RC_0RF0LG_1RD0RE_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20229_14 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1RD_1RG0LE_0RC1LF_0LD0RA_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
