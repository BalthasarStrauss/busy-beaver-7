(* SBC7_12624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12624_00 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RA0RA_0LE0RG_0RF0LA_0LC1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12624_01 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RE0RA_0LE0RC_1RA1RF_0LG---_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12624_02 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB0RA_0LE0LE_1LF1LB_1LC0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB0LA_0RE0RE_1RF1RB_1RC0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12624_03 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RF0RA_1RE---_1LG0RF_0RB0LE_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12624_04 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LE1RB_0LE0RC_0RF0LG_1LG0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RE1LB_0RE0LC_0LF0RG_1RG0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12624_05 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RF0LD_0RE1LB_1RC1RG_---0RA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12624_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD1LC_0LE0RA_1RA1LC_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12624_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RG0LD_1RE1LB_1RA---_0RG0LB_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12624_08 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LF1RA_0LC1LE_1LF---_1RB0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RF1LA_0RC1RE_1RF---_1LB0RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12624_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0LD_0RE0RF_0LB---_0LC0RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10001 d1=11101 d1a=111 *)
Lemma sbc7_12624_10 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0RF_1LE1LB_1LA---_0RG0LA_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0LF_1RE1RB_1RA---_0LG0RA_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B F [0] [1] [1;1;1] [1] [1;0;0;0;1] [1;1;1;0;1] [1;1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_12624_11 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA---_0RG1LE_1LF0RF_1RB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA---_0LG1RE_1RF0LF_1LB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12624_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE1RF_1LA1RC_---1LG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12624_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LF0LA_0RE1RB_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RF0RA_0LE1LB_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12624_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0RF0LA_1LG1RB_0LC1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0LF0RA_1RG1LB_0RC1RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
