(* SBC7_19848.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19848) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19848_00 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LF0LD_0RE0RG_1LB0RA_1RF1RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19848_01 : ~halts (TM_from_str "1RB1LF_0LC1LE_1LA0LD_0RB---_1RG1RF_0LC0RE_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_1RA0RD_0LB---_1LG1LF_0RC0LE_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19848_02 : ~halts (TM_from_str "1RB1LF_0LC1LE_1LD1RD_0RE1LA_1RC0LD_0LE0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_1RD1LD_0LE1RA_1LC0RD_0RE0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19848_03 : ~halts (TM_from_str "1RB1LF_0LC1LF_1RE1LD_0LE0LG_1LB0RF_0RE1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RF_1LE1RD_0RE0RG_1RB0LF_0LE1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19848_04 : ~halts (TM_from_str "1RB1LF_0LC1LG_0RC1RD_1RE0RB_1LA0LC_0LE0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_0LC1LD_1LE0LB_1RA0RC_0RE0RA_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19848_05 : ~halts (TM_from_str "1RB1LF_0LC1RA_0RG0LD_0RE1LB_0LF1RC_1LD0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LA_0LG0RD_0LE1RB_0RF1LC_1RD0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19848_06 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD0LD_0RE0RF_1LB1RC_0LE0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=100110 d1a=11 *)
Lemma sbc7_19848_07 : ~halts (TM_from_str "1RB1LF_0LC1RC_0RE1RD_0RB0LA_1RF---_1LA1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LC_0LE1LD_0LB0RA_1LF---_1RA1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A D [0] [1] [1;1;0] [1] [1;0;0;1;1;1] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19848_08 : ~halts (TM_from_str "1RB1LF_0LC1RD_0LA1RD_0RE0LG_1LC0RC_0LD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LD_0RA1LD_0LE0RG_1RC0LC_0RD0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19848_09 : ~halts (TM_from_str "1RB1LF_0LC1RD_0LA1RD_0RE0LG_1LC0RC_0LD0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LD_0RA1LD_0LE0RG_1RC0LC_0RD0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19848_10 : ~halts (TM_from_str "1RB1LF_0LC1RD_0LF0LD_0RE0RG_1LB0RA_1RF1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19848_11 : ~halts (TM_from_str "1RB1LF_0LC1RD_0LF0LD_0RE0RG_1LB0RA_1RF1RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19848_12 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA0LC_1RE1RG_0RA0RD_0RC1LF_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19848_13 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LB0LD_1RE0LA_0RF0RG_0RB0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19848_14 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LB0LD_1RE0LA_0RF1LG_0RB0RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
