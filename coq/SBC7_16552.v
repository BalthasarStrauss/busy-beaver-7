(* SBC7_16552.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16552) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16552_00 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LC_1LE0RG_1RF---_1LE0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RC_1RE0LG_1LF---_1RE0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16552_01 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LC_1LE1LE_1RF---_1LD0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RC_1RE1RE_1LF---_1RD0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16552_02 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LB_1RC0RE_0LC0LF_0RA---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RB_1LC0LE_0RC0RF_0LA---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_16552_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LB_1RC0RE_0LC0LF_0RA---_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RB_1LC0LE_0RC0RF_0LA---_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A C [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_16552_04 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD0LC_1LE0RF_---1LA_0RA1LB_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1LD0RC_1RE0LF_---1RA_0LA1RB_1LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;1;1] [0] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_16552_05 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE0LD_1RE1LF_1RB0RA_1RA0LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16552_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RF1LA_0LA0RE_0RB1LA_0LD0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1LF1RA_0RA0LE_0LB1RA_0RD0RE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_16552_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA0RC_0RF1RE_1RB0LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA0LC_0LF1LE_1LB0RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16552_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1LD_1LA1LE_0RC0LF_0RA---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1RD_1RA1RE_0LC0RF_0LA---_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16552_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_---0LE_0LA1RF_0RB0LD_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_---0RE_0RA1LF_0LB0RD_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16552_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_0RF1RB_0LA1RB_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_0LF1LB_0RA1LB_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16552_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA0RE_1RC0LF_0RA---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA0LE_1LC0RF_0LA---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16552_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA0LD_1LA---_1LF0LG_0RG0LB_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0LA0RD_1RA---_1RF0RG_0LG0RB_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16552_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA0LD_1LA0RF_1RD---_0RB0LD_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16552_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA0LD_1LA0RF_1RD---_0RB0LD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
