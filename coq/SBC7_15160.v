(* SBC7_15160.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15160) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15160_00 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD1RA_0RE---_0LB1LF_0LA1LC_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15160_01 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD1RA_0RE0RB_0LB1LF_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15160_02 : ~halts (TM_from_str "1RB0RG_0RC1RG_1RD0LC_0LE0RA_1LF0LE_1RD1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1LD0RC_0RE0LA_1RF0RE_1LD1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15160_03 : ~halts (TM_from_str "1RB0RG_0RC1RG_1RD0LC_0LE0RA_1LF0LE_1RD1LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1LD0RC_0RE0LA_1RF0RE_1LD1RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15160_04 : ~halts (TM_from_str "1RB0RG_0RC1RG_1RD0LF_0LE0RA_1LF0LE_1RD1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1LD0RF_0RE0LA_1RF0RE_1LD1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15160_05 : ~halts (TM_from_str "1RB0RG_0RC1RG_1RD0LF_0LE0RA_1LF0LE_1RD1LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1LD0RF_0RE0LA_1RF0RE_1LD1RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15160_06 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1LE_1LE0LC_1RF0LD_1RA1RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15160_07 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1LF_1RE1RB_0RA0LE_0RF1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15160_08 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1RE_0LE0RC_1RF1RB_0RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15160_09 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1RE_0LE1LB_1RF1RB_0RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15160_10 : ~halts (TM_from_str "1RB0RG_1LB0LC_0RA1LD_0RE0RC_1RA0LF_1LE1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15160_11 : ~halts (TM_from_str "1RB0RG_1LB0LC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15160_12 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD1RF_1LE0LC_1RF0RC_0RD0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15160_13 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LD_0RE0LA_1RF1RC_0LD1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15160_14 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LD_0RE0LA_1RF1RC_1LE1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
