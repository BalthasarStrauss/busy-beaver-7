(* SBC7_14079.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14079) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14079_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LD1LA_0LC0RA_---1RC_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LG_1RD1RA_0RC0LA_---1LC_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14079_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LD1LA_0LC0RA_---1RC_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LG_1RD1RA_0RC0LA_---1LC_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14079_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LC_0LC0RA_1LA1LB_1RG---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14079_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_0LE---_1LA1RE_1LB1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14079_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA---_1LA1RD_1LB1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14079_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA---_1LA1RE_1LB1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14079_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD---_0LC1LA_1RF1LE_1LE0RD_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14079_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD---_0LC1LA_1RF1LE_1RE0RD_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14079_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD---_0LD1LA_1RF1LE_1LE0RD_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14079_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD---_0LD1LA_1RF1LE_1RE0RD_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14079_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD---_1RE1LD_0RF0RA_1LC1RC_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14079_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0RA_0RB1RE_1LA0LF_1LA1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14079_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0RA_0RF1RE_1LA1RD_1RC1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14079_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1LA_1LB1RE_1RF0LF_0RD0RC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14079_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RA_1RE0LF_1LC---_1LB---_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
