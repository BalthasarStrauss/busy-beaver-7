(* SBC7_16308.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16308) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16308_00 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_---0LA_0LF0LC_0RB1RG_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16308_01 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_---0LA_0LF0LC_0RB1RG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16308_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_---0LA_0LF0LG_0RB1RF_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16308_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_---0LA_0LF0LG_0RB1RF_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16308_04 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_---0LA_0LF1LF_0RB1RF_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16308_05 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_0RE0LA_0LF0LC_0RB1RD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16308_06 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1LA1RD_---0LF_1LB1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LA_1RA1LD_---0RF_1RB1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16308_07 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1LA1RD_---1RF_1LB1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LA_1RA1LD_---1LF_1RB1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16308_08 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RB0LA_0RE1LF_0RB---_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16308_09 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RC_0LA1LE_0LF0LB_0LG---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LC_0RA1RE_0RF0RB_0RG---_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16308_10 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RC_0LA1LE_0LF0LB_0RG---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LC_0RA1RE_0RF0RB_0LG---_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16308_11 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RC_0LA1LE_1LF0LB_0RB---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LC_0RA1RE_1RF0RB_0LB---_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16308_12 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RC_0LA1LE_1LF0LB_1RE---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LC_0RA1RE_1RF0RB_1LE---_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16308_13 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LE_---0LA_0LB0RF_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RE_---0RA_0RB0LF_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16308_14 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LE_0RD0LA_0LB0RF_1LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RE_0LD0RA_0RB0LF_1RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
