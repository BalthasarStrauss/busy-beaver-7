(* SBC7_13754.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13754) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13754_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD0RG_1LE0RA_0LB0LB_1LE1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13754_01 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LA---_1LA0LE_0RF1RD_1RG0RF_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13754_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LD---_0LF0RE_1RF1LE_1LG0RA_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_0RD---_0RF0LE_1LF1RE_1RG0LA_1LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13754_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LD---_0LF0RE_1RF1RD_1LG0RA_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_0RD---_0RF0LE_1LF1LD_1RG0LA_1LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13754_04 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LD0RA_1LE1RD_1RF0LA_0RB1RF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13754_05 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LD0RA_1LE1RD_1RF0LA_0RB1RF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13754_06 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LD1LA_0LB0RE_1RF0LD_1LB1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_0RD1RA_0RB0LE_1LF0RD_1RB1LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13754_07 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA---_1LA0LE_0RF1RC_1RG0RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13754_08 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA---_1LA0LE_0RF1RD_1RG0RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13754_09 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA---_1RE0LB_0RF0RG_0LB1RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13754_10 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0LE_1RB0LB_0RG0RF_1RA---_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13754_11 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0LE_1RB0LB_0RG0RF_1RD---_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13754_12 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0LF_0RE0LB_0LA0RG_1RD0RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13754_13 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0LF_1RB1LE_0LB1LC_---0RA_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0RF_1LB1RE_0RB1RC_---0LA_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13754_14 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0LF_1RB1LE_0LB1LC_---0RD_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0RF_1LB1RE_0RB1RC_---0LD_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
