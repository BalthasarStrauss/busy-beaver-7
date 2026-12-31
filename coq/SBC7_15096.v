(* SBC7_15096.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15096) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15096_00 : ~halts (TM_from_str "1RB0RG_0LC0LC_0RE1LD_1LB1RF_1LF1LF_1RA0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15096_01 : ~halts (TM_from_str "1RB0RG_0LC0LC_1LA1LD_1RE0LF_1RA1RD_0RC0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15096_02 : ~halts (TM_from_str "1RB0RG_0LC0LC_1LA1LD_1RE1LA_1RA1RF_1RE---_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15096_03 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RE0LD_1LC1RD_---1RF_1LE1RA_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_15096_04 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RG1LD_0LE0LB_0RF1RA_1LB0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15096_05 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LD0RC_0LE0RF_1RA0LA_1RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15096_06 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RA1LD_0RE1RF_0RA0LF_1LC0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15096_07 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15096_08 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RF1LD_1LE1LB_0LC0LG_0RA---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LF1RD_1RE1RB_0RC0RG_0LA---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15096_09 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RF1LD_1LE1LB_0RD0LG_0RA---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LF1RD_1RE1RB_0LD0RG_0LA---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15096_10 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RF1LD_1LE1LG_0LC0LB_0RA---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LF1RD_1RE1RG_0RC0RB_0LA---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15096_11 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RF1LD_1LE1LG_0LC0LE_0RA---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RD_1LF1RD_1RE1RG_0RC0RE_0LA---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15096_12 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RF1LD_1RD1LE_0LC1LB_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RE_1LF1RD_1LD1RE_0RC1RB_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15096_13 : ~halts (TM_from_str "1RB0RG_0LC0LF_0LE0RD_1LC0RA_1RA0LA_1RE0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15096_14 : ~halts (TM_from_str "1RB0RG_0LC0LF_1LE0RD_1RC1LD_0LA1LF_1LB1LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RF_1RE0LD_1LC1RD_0RA1RF_1RB1RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
