(* SBC7_12591.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12591) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12591_00 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_1LC0RF_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12591_01 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA0RF_0RD0LB_0RC---_0LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12591_02 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA0RF_0RD1RB_0RC0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12591_03 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RF1LD_0RE1LG_1LB1RF_0RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1LF1RD_0LE1RG_1RB1LF_0LD1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A B [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12591_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1LD_1LE---_1RF0RC_0RG1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12591_05 : ~halts (TM_from_str "1RB0LB_1LC---_0LF0LD_0RE1LA_1LC0RG_1RD1LE_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RF0RD_0LE1RA_1RC0LG_1LD1RE_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_12591_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RE1LD_0LE1LB_0RF1RG_1RE---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [1] [0] [1] [0] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12591_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE1LD_0LE---_1RF1LB_0RB1LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE1RD_0RE---_1LF1RB_0LB1RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12591_08 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RF0LD_1LA1RG_---1LC_1LA0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_1LF0RD_1RA1LG_---1RC_1RA0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12591_09 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1RG_0LA---_0RF1RE_1LD0RG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12591_10 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1LE_0RE0LA_1RC0RF_---1RA_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12591_11 : ~halts (TM_from_str "1RB0LB_1RC1LC_0LD0RF_1LB1LE_1LB1LB_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RC_0RD0LF_1RB1RE_1RB1RB_0LG1LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12591_12 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LE_0LA0RB_0RC0RF_1RA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12591_13 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA1LG_0LC1LF_1LB---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA1RG_0RC1RF_1RB---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12591_14 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0LC_1LE1RG_0LF0RC_1RC1RB_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
