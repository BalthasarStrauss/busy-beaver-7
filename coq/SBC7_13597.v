(* SBC7_13597.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13597) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13597_00 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_0LE---_1RF1LG_0RC1LB_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_0RE---_1LF1RG_0LC1RB_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13597_01 : ~halts (TM_from_str "1RB0LD_0LB1LC_0LD0LA_0RE0RG_1RF0RC_1LC1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13597_02 : ~halts (TM_from_str "1RB0LD_0LB1LC_0RA---_0LE1RF_1RF1LG_0RG0LB_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_0LA---_0RE1LF_1LF1RG_0LG0RB_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13597_03 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0LG_1RF1RB_0RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0RG_1LF1LB_0LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13597_04 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD1LG_1RE0RB_1RB1RF_0RD0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13597_05 : ~halts (TM_from_str "1RB0LD_0LB1LC_1RD0LA_1LC0RE_1RF1RC_0LE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13597_06 : ~halts (TM_from_str "1RB0LD_0LB1RC_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13597_07 : ~halts (TM_from_str "1RB0LD_0LB1RC_0RD---_1LE0RA_0LF0RF_1LA0LG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_0LD---_1RE0LA_0RF0LF_1RA0RG_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13597_08 : ~halts (TM_from_str "1RB0LD_0LB1RC_0RD---_1LE1RF_0LF1RG_1RB1LG_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13597_09 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA---_1RE0RF_1LD1RG_0LB1LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13597_10 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA---_1RE0RF_1LD1RG_0LC1LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13597_11 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD---_0LE0RA_0RC1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13597_12 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD---_0LE0RA_0RG1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13597_13 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD---_1LA1RE_1LA0RF_1RD1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13597_14 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD---_1LE0LG_0LG0LF_1RA1LE_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
