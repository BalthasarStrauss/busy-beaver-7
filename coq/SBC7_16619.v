(* SBC7_16619.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16619) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16619_00 : ~halts (TM_from_str "1RB1RB_0LC1LF_1RF1LD_1LE0RB_0LC1RA_0RD0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RF_1LF1RD_1RE0LB_0RC1LA_0LD0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16619_01 : ~halts (TM_from_str "1RB1RB_0LC1LG_1RE1LD_0LE0RF_0RF0LB_1LB0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RG_1LE1RD_0RE0LF_0LF0RB_1RB0LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16619_02 : ~halts (TM_from_str "1RB1RB_0LC1RA_0LD0RB_1RE1LB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_16619_03 : ~halts (TM_from_str "1RB1RB_0LC1RC_0RF1LD_1LE0RB_1LF1LG_1RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LC_0LF1RD_1RE0LB_1RF1RG_1LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16619_04 : ~halts (TM_from_str "1RB1RB_0LC1RC_1LF0RD_1RE0RB_0LB1LG_1LA1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LC_1RF0LD_1LE0LB_0RB1RG_1RA1RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16619_05 : ~halts (TM_from_str "1RB1RB_0LC1RE_0RD1LB_0LE0RF_1RF0LA_0RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16619_06 : ~halts (TM_from_str "1RB1RB_0LC1RE_1LD0LD_0RB1LE_0RF0LF_1RD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1RD0RD_0LB1RE_0LF0RF_1LD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16619_07 : ~halts (TM_from_str "1RB1RB_0LC1RE_1LD0LD_0RB1LG_0RF0LD_1RD---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1RD0RD_0LB1RG_0LF0RD_1LD---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16619_08 : ~halts (TM_from_str "1RB1RB_0LC1RE_1LD0LD_0RB1LG_0RF0RG_1RD---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1RD0RD_0LB1RG_0LF0LG_1LD---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16619_09 : ~halts (TM_from_str "1RB1RB_0LC1RE_1LD0LD_0RB1LG_0RF1RB_1RD---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1RD0RD_0LB1RG_0LF1LB_1LD---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16619_10 : ~halts (TM_from_str "1RB1RB_0LC1RE_1LD0LD_0RB1LG_0RF1RG_1RD---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1RD0RD_0LB1RG_0LF1LG_1LD---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16619_11 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RB0LD_1LC1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16619_12 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RB0LD_1LC1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16619_13 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RD0LB_0RE1RB_1LC1RF_0RC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16619_14 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RD0LB_1RA1LA_1LC1RF_0RC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
