(* SBC7_12608.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12608) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12608_00 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LF_1RF0RG_1LD1RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12608_01 : ~halts (TM_from_str "1RB0RB_1RC1RC_1RD0RA_0LE0RG_0LF1LE_1RF1RC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12608_02 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LB1LE_0RA0RC_---0LF_0RA1LG_0LC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12608_03 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LB_1LE0RG_1LF0LF_1LC---_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RB_1RE0LG_1RF0RF_1RC---_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12608_04 : ~halts (TM_from_str "1RB0RC_0LA1LD_0LD---_1RE0RG_0RF0LE_1LC1RA_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12608_05 : ~halts (TM_from_str "1RB0RC_0LA1RG_0RD0LD_1LE1RA_0LF0RB_1LA1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12608_06 : ~halts (TM_from_str "1RB0RC_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0RE1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12608_07 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LG---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD0RF_1RE0RB_1LB1RC_1RG---_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_12608_08 : ~halts (TM_from_str "1RB0RC_1LA1LE_1LD1RD_0LE0RG_1RA1LF_0LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_1RD1LD_0RE0LG_1LA1RF_0RD1LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12608_09 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12608_10 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LD1LD_1RA1LE_0LB0LF_1LG0LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_0RD1RD_1LA1RE_0RB0RF_1RG0RD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12608_11 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LE1LD_1RA1LF_1RA---_0LB0LG_1LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_0RE1RD_1LA1RF_1LA---_0RB0RG_1RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12608_12 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LF0LD_1RE1RF_0RF1LG_0LA1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12608_13 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12608_14 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LE1LD_0RA---_1RF1LA_0RB0LC_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0RE1RD_0LA---_1LF1RA_0LB0RC_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
