(* SBC7_19804.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19804) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19804_00 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1LF0LA_0RE0LC_0RB---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19804_01 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RB0LA_0RF0LC_0RB0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19804_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RB0LA_0RF1LE_0RB0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19804_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RF0LA_0RE0LC_---0RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19804_04 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RF0LA_0RE0LC_0LF0RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19804_05 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RF0LA_0RE0LC_0RB0LG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19804_06 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RF0LA_0RE0LC_0RB0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19804_07 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RF0LA_0RE0LC_1LC0RB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19804_08 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RF0LA_0RE0LC_1LD0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19804_09 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RF0LA_0RE0LC_1LG0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19804_10 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RF0LA_0RE0LF_1LD0RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19804_11 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_1RF0LA_0RE0LF_1LD0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19804_12 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RE_0LB0LA_1LF1RB_1LD0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LE_0RB0RA_1RF1LB_1RD0RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19804_13 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RC0RE_0LB0LD_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LC0LE_0RB0RD_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19804_14 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RD0LA_0LB1LC_0RF0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LD0RA_0RB1RC_0LF0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
