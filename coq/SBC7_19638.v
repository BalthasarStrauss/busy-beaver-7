(* SBC7_19638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19638_00 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LF_0LF1LE_0LA0LG_1RD0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RF_0RF1RE_0RA0RG_1LD0LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19638_01 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1LF1LE_0LA0LG_0RB0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1RF1RE_0RA0RG_0LB0LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19638_02 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1LF1LE_0LC0LG_0LC0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1RF1RE_0RC0RG_0RC0LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19638_03 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1RF1LE_0LC0LG_0LC0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1LF1RE_0RC0RG_0RC0LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19638_04 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD1RE_1LA1LE_0LG0RF_0RB0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F B [1] [0] [0;1;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19638_05 : ~halts (TM_from_str "1RB1LD_1RC1RC_0RD0RB_1LE1LF_1LA0LG_1RC---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LC_0LD0LB_1RE1RF_1RA0RG_1LC---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_19638_06 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LA---_1LF1RE_0RF1LE_1RB0RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F D [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_19638_07 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RB_0RD0RF_1LC0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;1;1] [0;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_19638_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RB_0RD0RF_1LC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;1;1] [0;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_19638_09 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RB_0RD0RG_1LC0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;1;1] [0;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19638_10 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_0LC1LA_0RG0RB_0RD---_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19638_11 : ~halts (TM_from_str "1RB1LD_1RC1RE_0RD0LF_1LE1RC_0LA0RC_0LG0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_0LD0RF_1RE1LC_0RA0LC_0RG0LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19638_12 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LF1LE_0RA0LG_0LE0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA---_1RF1RE_0LA0RG_0RE0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19638_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LF1LE_0RA0LG_0LE1RD_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA---_1RF1RE_0LA0RG_0RE1LD_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_19638_14 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LA_1LC0RB_1RD0RF_0RG1RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
