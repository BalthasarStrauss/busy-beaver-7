(* SBC7_16407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16407_00 : ~halts (TM_from_str "1RB1LF_1LC---_0RA0LD_0LE0RF_0RF0LB_1RG0LA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0LA0RD_0RE0LF_0LF0RB_1LG0RA_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16407_01 : ~halts (TM_from_str "1RB1LF_1LC---_0RE1RD_0LA1RC_1LD1RC_0LG0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0LE1LD_0RA1LC_1RD1LC_0RG0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16407_02 : ~halts (TM_from_str "1RB1LF_1LC---_0RG0LD_1RE0LA_0RF0LB_1LF1RC_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16407_03 : ~halts (TM_from_str "1RB1LF_1LC---_1LE1LD_1LC0RA_1RD0LG_0RF1RE_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1RE1RD_1RC0LA_1LD0RG_0LF1LE_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16407_04 : ~halts (TM_from_str "1RB1LF_1LC---_1RA1RD_1RE0RE_0LF1RE_0LA1RG_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16407_05 : ~halts (TM_from_str "1RB1LF_1LC---_1RD0LD_0RC1RE_0LA1RG_0LA0RE_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16407_06 : ~halts (TM_from_str "1RB1LF_1LC---_1RE0RD_0RG0RB_1RD0LA_0LE0RC_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16407_07 : ~halts (TM_from_str "1RB1LF_1LC---_1RE1LD_1RE0LF_1LA0RC_1LC1LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1LE1RD_1LE0RF_1RA0LC_1RC1RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16407_08 : ~halts (TM_from_str "1RB1LF_1LC---_1RF1LD_1LE0RF_1LF0LC_0RG0LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1LF1RD_1RE0LF_1RF0RC_0LG0RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16407_09 : ~halts (TM_from_str "1RB1LF_1LC0LA_0LG1LD_1RE0RB_1RG1RF_0RD0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16407_10 : ~halts (TM_from_str "1RB1LF_1LC0LA_1LA1LD_1RE0RD_0RB1RE_0RB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RA_1RA1RD_1LE0LD_0LB1LE_0LB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16407_11 : ~halts (TM_from_str "1RB1LF_1LC0LA_1LA1LD_1RE0RD_0RB1RE_1LD1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RA_1RA1RD_1LE0LD_0LB1LE_1RD1RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16407_12 : ~halts (TM_from_str "1RB1LF_1LC0LB_0LD1LC_1RE1RG_0RA---_1RD0RD_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16407_13 : ~halts (TM_from_str "1RB1LF_1LC0LB_1LD1LA_1LE1RA_0RF---_0LG1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RB_1RD1RA_1RE1LA_0LF---_0RG1LG_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16407_14 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RE0LD_1LB1LG_1LA1RE_0LA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RB_1LE0RD_1RB1RG_1RA1LE_0RA0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [1;1;1] [0] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.
