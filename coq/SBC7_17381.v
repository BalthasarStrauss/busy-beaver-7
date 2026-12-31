(* SBC7_17381.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17381) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17381_00 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD0RF_1LE0LD_0LA0RE_1LD0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD0LF_1RE0RD_0RA0LE_1RD0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17381_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1LA0LF_1LG0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1RA0RF_1RG0RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17381_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LG_1RF---_1RB0LD_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RG_1LF---_1LB0RD_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17381_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1LE0LG_1RB0LF_0LC1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD0RD_1RE0RG_1LB0RF_0RC1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17381_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1LE1LA_0LF0LG_0RA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD0RD_1RE1RA_0RF0RG_0LA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17381_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_1LE1LC_1RF0LG_---1RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_1RE1RC_1LF0RG_---1LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=011 d1a=011 *)
Lemma sbc7_17381_06 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RB1LD_1LA0LE_0LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LB1RD_1RA0RE_0RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17381_07 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD0RA_0RA0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD0LA_0LA0RE_0RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17381_08 : ~halts (TM_from_str "1RB1RB_0RC1RB_1LD0RA_0RE---_0LG0LF_1LE1LD_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LB_1RD0LA_0LE---_0RG0RF_1RE1RD_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17381_09 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RA0LD_1RE0LE_1LD0LF_0LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LC_1LA0RD_1LE0RE_1RD0RF_0RG1LF_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;1;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17381_10 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD0LC_1LE0LG_1RA0LB_1RA0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD0RC_1RE0RG_1LA0RB_1LA0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17381_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC0RA_1LA0LA_0RA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC0LA_1RA0RA_0LA1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17381_12 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LE_0RA0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RE_0LA0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17381_13 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1LA---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1RA---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17381_14 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LE0LD_1LA0LF_0RB0LA_0LG1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RE0RD_1RA0RF_0LB0RA_0RG1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
