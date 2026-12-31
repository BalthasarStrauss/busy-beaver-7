(* SBC7_16567.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16567) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16567_00 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1RE0LA_1LF0RA_0LE0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_1LE0RA_1RF0LA_0RE0LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16567_01 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1RE0LC_1RA0RA_0LG0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16567_02 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0RD_1RE0LB_1LE1LB_0LA0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0LD_1LE0RB_1RE1RB_0RA0LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16567_03 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD0LD_0LE0RF_1LA0LF_1RC0RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16567_04 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD0LD_0LE0RF_1LA1RE_1RC0RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16567_05 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE0LD_0LC1RB_1RA0RG_0RA0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_16567_06 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE0LD_1LB1LA_0RF0LE_0RA0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16567_07 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE1LD_0LB0LG_1RB0RE_0RA0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16567_08 : ~halts (TM_from_str "1RB1LG_1LC1RG_0RA0LD_1LE---_1RF0RA_0LC0RA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_0LA0RD_1RE---_1LF0LA_0RC0LA_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16567_09 : ~halts (TM_from_str "1RB1LG_1LC1RG_0RA0LD_1LE---_1RF0RA_0LC0RF_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_0LA0RD_1RE---_1LF0LA_0RC0LF_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16567_10 : ~halts (TM_from_str "1RB1LG_1RC---_0LD1LF_0LA0RE_1LF0LC_0LA0RF_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD1RF_0RA0LE_1RF0RC_0RA0LF_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_16567_11 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RF_1LE1RA_0RC0RE_0LA0LA_0LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A F [1] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16567_12 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0LE_1LB0RD_0LA1RF_0RG0LC_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD0RE_1RB0LD_0RA1LF_0LG0RC_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16567_13 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RG_1LE0LD_1LF0LA_0RA0LC_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LG_1RE0RD_1RF0RA_0LA0RC_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16567_14 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1LF_0RC0LE_0LA1RD_0LA0RF_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD1RF_0LC0RE_0RA1LD_0RA0LF_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
