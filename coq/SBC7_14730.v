(* SBC7_14730.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14730) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14730_00 : ~halts (TM_from_str "1RB0RD_0LC1RF_0RG0LD_0LE---_1RF1LB_0RB1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_0LG0RD_0RE---_1LF1RB_0LB1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14730_01 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1RC_0LF0LE_0RB1RC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14730_02 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1RC_0LF0RE_0LA1LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14730_03 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1RC_0LF0RE_0LB1LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14730_04 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1RC_0LF0RE_0LD1LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14730_05 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1RC_0LF0RE_1LB1LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14730_06 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LE1LD_1RA0LE_1RA0LC_1LC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1RE1RD_1LA0RE_1LA0RC_1RC0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14730_07 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LE1LD_1RA0LE_1RA0LC_1LC0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1RE1RD_1LA0RE_1LA0RC_1RC0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14730_08 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LF0RD_0RE---_1LB1RA_0RE0RG_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14730_09 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD0LB_0RE1RB_1LC---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14730_10 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD0LB_0RE1RE_1LC1RG_0LD---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_14730_11 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD0LB_1RE1RB_1RB---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14730_12 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RF1LD_1LE0RB_0LC0LG_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1LF1RD_1RE0LB_0RC0RG_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14730_13 : ~halts (TM_from_str "1RB0RD_0LC1RG_0LD1LC_0RE1RG_0LF---_1RA0LA_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14730_14 : ~halts (TM_from_str "1RB0RD_0LC1RG_0LE0RD_1LB1RB_1RF1RB_1RA---_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
