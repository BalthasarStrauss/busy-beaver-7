(* SBC7_16760.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16760) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16760_00 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LA1LD_0RE0LC_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16760_01 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LB1LD_1LF0LC_1LD0RA_0LG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_1RB1RD_1RF0RC_1RD0LA_0RG1LF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16760_02 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LG1LD_0LB0LD_0RF0LB_1RA---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E C [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16760_03 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0RD_1LB0LD_1RC1LF_0LG---_0LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C A [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16760_04 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RE1LD_1LA0LD_1RF0RG_1RA0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E C [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16760_05 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RF0LD_0LE1LD_0RF1RG_1LC0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16760_06 : ~halts (TM_from_str "1RB1RC_1LA0RF_---0LD_1LB1LE_0LD0LC_1LG1RF_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_---0RD_1RB1RE_0RD0RC_1RG1LF_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16760_07 : ~halts (TM_from_str "1RB1RC_1LA0RF_---0RD_1LB0LE_1LD1LC_0RG1RF_1LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_---0LD_1RB0RE_1RD1RC_0LG1LF_1RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16760_08 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_0LB0LE_1LD0LC_1RG1LA_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_---1RD_0RB0RE_1RD0RC_1LG1RA_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16760_09 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_1LA0RE_0RF0LF_1LD1RG_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16760_10 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LE0RD_0LE0LG_0RB1LF_1LC0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_0RE0LD_0RE0RG_0LB1RF_1RC0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16760_11 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LE1RD_1LE0RB_1RA0LC_1RG1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16760_12 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RA1LD_0LE0LD_1LA0RC_0RG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16760_13 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RB1LD_0LB0LE_0RD1LE_1RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16760_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RB1LD_0RE0LD_0LB---_1RG0LB_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
