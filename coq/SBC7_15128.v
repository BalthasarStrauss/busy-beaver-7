(* SBC7_15128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15128_00 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1RE_0LE0LB_0RG1RF_0LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15128_01 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD---_0LE0RG_1RE1RF_0LA1RB_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15128_02 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD---_0LE0RG_1RE1RF_0LD1RB_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15128_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD---_0LE0RG_1RE1RF_0LD1RB_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15128_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD---_0LE1RF_1RE1RF_0LA1RB_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15128_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0LE_1RE0LE_0RF1LB_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15128_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0LF_1LE0LB_1RF1LC_1LD0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD0RF_1RE0RB_1LF1RC_1RD0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15128_07 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0LF_1LE0LB_1RF1LC_1LD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD0RF_1RE0RB_1LF1RC_1RD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15128_08 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0LG_1RE0LE_0RF1LB_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15128_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1LC_0LE0RA_1LA1LF_1LA---_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1RC_0RE0LA_1RA1RF_1RA---_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15128_10 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1LC_0LE0RA_1LA1LF_1LA---_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1RC_0RE0LA_1RA1RF_1RA---_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15128_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1LC_0LE0RA_1LF1LE_1RB0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1RC_0RE0LA_1RF1RE_1LB0RD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15128_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1LC_0LE0RA_1LF1LE_1RB0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1RC_0RE0LA_1RF1RE_1LB0LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15128_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1LC_0LE0RF_1LF1LE_1RB0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1RC_0RE0LF_1RF1RE_1LB0RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15128_14 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1LC_0LE0RF_1LF1LE_1RB0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1RC_0RE0LF_1RF1RE_1LB0LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
