(* SBC7_13718.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13718) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13718_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_---0RD_1RE1LD_1RF1LA_1RA1RG_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=01 *)
Lemma sbc7_13718_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_---1LD_1RA1LE_1LA1LG_1RB1RF_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_---1RD_1LA1RE_1RA1RG_1LB1LF_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13718_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RD_0RB0LE_0RB1RF_0RG---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13718_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RD_0RB0LE_0RG1RF_0RG---_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13718_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RD_0RB0LE_0RG1RF_0RG---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13718_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RD_0RG0LE_0RG1RF_0RG---_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13718_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LD_1LE0RC_1LA0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RD_1RE0LC_1RA0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13718_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE1LD_1LB1LG_0RF---_1RB1RF_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RE1RD_1RB1RG_0LF---_1LB1LF_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13718_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE1LD_1LB1LG_1LF---_1RB1RF_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RE1RD_1RB1RG_1RF---_1LB1LF_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_13718_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LF1LD_0LE0LG_0RB---_1RA0RC_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RF1RD_0RE0RG_0LB---_1LA0LC_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [1;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13718_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LF1RA_1LD1LE_0LB0LA_1RG---_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RF1LA_1RD1RE_0RB0RA_1LG---_0LD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13718_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA1LC_0LE0LC_1RF1RE_1RA0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13718_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA1LC_0LE0LC_1RF1RE_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13718_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RB0LD_1LE1LB_1LA0LG_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LB0RD_1RE1RB_1RA0RG_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13718_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RB1LD_1LE1LB_1LA0RA_---0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LB1RD_1RE1RB_1RA0LA_---0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
