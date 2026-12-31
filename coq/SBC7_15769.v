(* SBC7_15769.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15769) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15769_00 : ~halts (TM_from_str "1RB1LD_1LC0LG_0LE0RD_---0RB_0LF0LC_1RA1LB_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_0RE0LD_---0LB_0RF0RC_1LA1RB_0LF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15769_01 : ~halts (TM_from_str "1RB1LD_1LC0LG_0LF0RA_0LE---_0RC1RC_1RA0LA_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15769_02 : ~halts (TM_from_str "1RB1LD_1LC0LG_0RD1RD_0LB0RE_1LF0RF_0LA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_0LD1LD_0RB0LE_1RF0LF_0RA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15769_03 : ~halts (TM_from_str "1RB1LD_1LC0LG_1LA0LD_1RE1LF_1LD0RA_0LB0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_1RA0RD_1LE1RF_1RD0LA_0RB0RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15769_04 : ~halts (TM_from_str "1RB1LD_1LC0LG_1LA0RA_1RE1RC_0RG0LF_---0LD_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15769_05 : ~halts (TM_from_str "1RB1LD_1LC0LG_1LE1RA_0RE0RD_1RC0LF_0LB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_1RE1LA_0LE0LD_1LC0RF_0RB0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_15769_06 : ~halts (TM_from_str "1RB1LD_1LC0LG_1LF1RA_0LE0RD_0RF---_1RC0LB_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_1RF1LA_0RE0LD_0LF---_1LC0RB_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G B [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15769_07 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RA0RA_0LE---_0RF0LA_0LC1RF_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15769_08 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LA0RD_0RF1LE_1LA---_0RE1RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15769_09 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LE1RD_0LB1LE_0RA0LF_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_0RE1LD_0RB1RE_0LA0RF_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15769_10 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LE1RD_0LB1LE_0RG0LF_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_0RE1LD_0RB1RE_0LG0RF_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15769_11 : ~halts (TM_from_str "1RB1LD_1LC0RA_0RA0LD_1RE---_0LE1LF_1RB0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_0LA0RD_1LE---_0RE1RF_1LB0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15769_12 : ~halts (TM_from_str "1RB1LD_1LC0RA_0RB1RA_1RB1LE_1LF0LG_0LB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_0LB1LA_1LB1RE_1RF0RG_0RB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15769_13 : ~halts (TM_from_str "1RB1LD_1LC0RA_0RF0LD_1RE---_0LE1LF_1RB0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_0LF0RD_1LE---_0RE1RF_1LB0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15769_14 : ~halts (TM_from_str "1RB1LD_1LC0RA_0RF0LD_1RE---_0LE1LF_1RB0LG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_0LF0RD_1LE---_0RE1RF_1LB0RG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
