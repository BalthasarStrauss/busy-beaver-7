(* SBC7_20263.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20263) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20263_00 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD1RD_0RE0LC_0RB0LF_1LA1RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20263_01 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD1RD_0RE0LC_0RB0LF_1LA1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_20263_02 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD1RF_0LA0LE_1LC1LD_0RB0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20263_03 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD1RG_0LA1LE_0RF0RF_0RB0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [1] [1] [1;0] [1] [0;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_20263_04 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RA_0LE---_1LF0RD_0LA0LE_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_20263_05 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RA_0LE---_1LF0RD_0LA0LE_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_20263_06 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RA_0LE---_1LF0RD_0LA0LE_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_20263_07 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1RA_1LA---_1RG1LF_0LA0LE_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F A [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_20263_08 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1RD_1LA0LF_---1LF_1LC0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD1LD_1RA0RF_---1RF_1RC0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=001111 d1a=001 *)
Lemma sbc7_20263_09 : ~halts (TM_from_str "1RB1RE_1RC1LA_1LD1LG_1LA1LE_0LG0RF_---0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RA_1RD1RG_1RA1RE_0RG0LF_---0RE_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [0;1;0] [1] [1;1;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20263_10 : ~halts (TM_from_str "1RB1RE_1RC1LB_0RD1LE_1LB---_0RG0LF_1RG1LB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20263_11 : ~halts (TM_from_str "1RB1RE_1RC1LB_0RD1LE_1LB1RE_0RF0LB_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20263_12 : ~halts (TM_from_str "1RB1RE_1RC1LB_0RD1LE_1LB1RE_0RF0LB_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20263_13 : ~halts (TM_from_str "1RB1RE_1RC1LB_0RD1LE_1LD1RE_0RF0LB_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20263_14 : ~halts (TM_from_str "1RB1RE_1RC1LB_0RD1LE_1LD1RE_0RF0LB_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
