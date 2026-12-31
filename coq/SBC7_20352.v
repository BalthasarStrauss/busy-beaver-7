(* SBC7_20352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20352_00 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RG0RD_0LE---_0LF1RA_1LB0RC_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LG0LD_0RE---_0RF1LA_1RB0LC_0LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_01 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RA---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_02 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RA---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_03 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RA---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=- *)
Lemma sbc7_20352_04 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LF1LA_0LB1LE_1LB---_0RA0LG_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_1RF1RA_0RB1RE_1RB---_0LA0RG_0LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_05 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LC_1LE0LB_0LF0RA_0RB---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_1LD1RC_1RE0RB_0RF0LA_0LB---_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_06 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LC_1LE0LB_0LF0RA_1RD---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_1LD1RC_1RE0RB_0RF0LA_1LD---_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_07 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LC_1LE0LB_1LF0RA_0LC---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_1LD1RC_1RE0RB_1RF0LA_0RC---_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_08 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LC_1LE0LB_1LF0RA_0RE---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_1LD1RC_1RE0RB_1RF0LA_0LE---_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_09 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LC_1LE0LB_1LF0RA_1LB---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_1LD1RC_1RE0RB_1RF0LA_1RB---_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_10 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LC_1LE0LB_1LF0RA_1RG---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_1LD1RC_1RE0RB_1RF0LA_1LG---_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20352_11 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RE1RD_0LB1LF_0RF---_0RA0RE_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_12 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RF0LD_0RE1LB_1LB0RF_0RA---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_13 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RF0LD_0RE1LB_1LB0RF_0RA---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20352_14 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RF0LD_0RE1LB_1LB0RF_0RA---_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
