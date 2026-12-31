(* SBC7_14216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14216_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1LA_1LA---_0LG0LD_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0RD_0LB1RA_1RA---_0RG0RD_1LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14216_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1LA_1LA---_0LG0LD_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0RD_0LB1RA_1RA---_0RG0RD_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14216_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RD_1RF0LC_0LD0LG_0RB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0LD_1LF0RC_0RD0RG_0LB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14216_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LD_0RB1LA_1LA---_1RG0LD_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RD_0LB1RA_1RA---_1LG0RD_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14216_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LD_0RB1LA_1LA0LB_1RC0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RD_0LB1RA_1RA0RB_1LC0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14216_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LD_0RB1LA_1RC---_1RG0LD_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RD_0LB1RA_1LC---_1LG0RD_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14216_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LD_0RB1LA_1RC0LB_1RC0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RD_0LB1RA_1LC0RB_1LC0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14216_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA0LD_1RA1LE_0LF1LG_1LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14216_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_14216_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RE0LD_1RA1LC_0RA0LF_---0LG_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14216_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA1RG_1RB0RA_1LD0RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA1LG_1LB0LA_1RD0LG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14216_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0RD_0RB1LA_1RC1RF_1LA1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14216_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA---_1RB0RC_0LG0RA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA---_1LB0LC_0RG0LA_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14216_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA---_1RB0RC_0LG0RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA---_1LB0LC_0RG0LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14216_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA---_1RB0RC_0LG0RD_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA---_1LB0LC_0RG0LD_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
