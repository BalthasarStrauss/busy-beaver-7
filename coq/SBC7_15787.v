(* SBC7_15787.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15787) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15787_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LG_1RB0RA_0RE0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15787_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB1LG_1RB0RA_0RE0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15787_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LC1RE_0RB1LA_0RG0RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15787_03 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RC0LD_1RE1LF_0RF0LC_0LA0RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_0LC0RD_1LE1RF_0LF0RC_0RA0LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15787_04 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RC0LD_1RE1LF_0RF0LC_0LA0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_0LC0RD_1LE1RF_0LF0RC_0RA0LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15787_05 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RF0RD_0RF1RE_1LA0RF_0RB0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15787_06 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LA1RC_---0RE_1RF0LF_0LC0RG_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_15787_07 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LD0LC_1LE1RF_1RA0RE_0RE0LF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15787_08 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LF1RA_0LF1RE_---0RC_1LA1LG_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_1RF1LA_0RF1LE_---0LC_1RA1RG_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15787_09 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LF1RA_0LF1RE_---0RC_1LA1LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_1RF1LA_0RF1LE_---0LC_1RA1RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15787_10 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LG0RA_1RE0RD_---1LF_1LA0LF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_1RG0LA_1LE0LD_---1RF_1RA0RF_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15787_11 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LG1RD_0LF0RE_0LF1RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_1RG1LD_0RF0LE_0RF1LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15787_12 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RA0LB_0RC1RE_1LA0RF_1RD1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15787_13 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RA0LB_0RC1RE_1LE0RF_1RD1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15787_14 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RE_0LF0RC_0RD0RG_0RG0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
