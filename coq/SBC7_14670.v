(* SBC7_14670.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14670) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14670_00 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0RC_1RE1LF_0RB0LG_0LE1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0LC_1LE1RF_0LB0RG_0RE1RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14670_01 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0RC_1RE1LF_0RB0LG_0LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0LC_1LE1RF_0LB0RG_0RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14670_02 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0RC_1RE1LF_0RB0LG_0LE1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0LC_1LE1RF_0LB0RG_0RE1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14670_03 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LE1LD_0RA---_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RE1RD_0LA---_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14670_04 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LE1LD_0RA---_1RF1LG_0RB0LC_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RE1RD_0LA---_1LF1RG_0LB0RC_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14670_05 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LE1LD_0RA---_1RF1LG_0RB0LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RE1RD_0LA---_1LF1RG_0LB0RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14670_06 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LE1LD_0RA---_1RF1LG_0RB0LC_0LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RE1RD_0LA---_1LF1RG_0LB0RC_0RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14670_07 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LE1LD_1RE---_1RG1LF_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RE1RD_1LE---_1LG1RF_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14670_08 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LE1RD_0RG0LE_1RF1LC_0RB---_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14670_09 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RD0LC_1LE1RG_0LF---_1RC0LC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14670_10 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RA1LD_0LE0LB_0LF0RC_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RB_1LA1RD_0RE0RB_0RF0LC_1LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14670_11 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_0LE1LG_0RF1RF_1LB0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_0RE1RG_0LF1LF_1RB0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14670_12 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB0RC_1RF0RA_---1LG_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB0LC_1LF0LA_---1RG_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14670_13 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB1LF_0LG0RA_0RA---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB1RF_0RG0LA_0LA---_1LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14670_14 : ~halts (TM_from_str "1RB0RC_1LC1LC_---0RD_0LE1RE_1LF0RA_1RG0LD_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
