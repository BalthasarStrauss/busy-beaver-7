(* SBC7_14068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14068) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14068_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1RB0LA_0RF0RG_1LE0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14068_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1RB0LA_1LD1RF_1LF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14068_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1RB0LA_1LF0RF_1LG0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14068_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RE_---0LE_1LA0LF_1LG0LG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14068_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RE_---0LE_1LA0LF_1LG1RC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14068_05 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RF_0LA0LE_1LA1RD_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14068_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RF_0LD0LE_1LA1RD_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14068_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RD_0LB0LE_1LF0RC_1RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LD_0RB0RE_1RF0LC_1LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14068_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RF_0LD1LA_0LC0RA_1LE0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LF_0RD1RA_0RC0LA_1RE0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14068_09 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RF_0LD1LA_0LC0RA_1LE0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LF_0RD1RA_0RC0LA_1RE0LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14068_10 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RF_0LD1LA_0LC0RA_1LE0RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LF_0RD1RA_0RC0LA_1RE0LG_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14068_11 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RF_0LD1LA_0LC0RA_1LE1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LF_0RD1RA_0RC0LA_1RE1LG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_14068_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD1RE_1LA0RG_0LD0LF_0LC1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;1;0;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14068_13 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD---_0RF1RE_1LA0LD_1RG0RC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14068_14 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD0RF_0RF1RE_1LA0LD_1RG---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.
