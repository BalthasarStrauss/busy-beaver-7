(* SBC7_11080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11080_00 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RE1RD_1RE---_0LF0RG_1RG1LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11080_01 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RG0LD_0LB0RB_0LC0LF_0RC---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0LG0RD_0RB0LB_0RC0RF_0LC---_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11080_02 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_1LA0RA_0LB0LF_1RB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_1RA0LA_0RB0RF_1LB0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11080_03 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_1LA0RA_0LB0LF_1RD0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_1RA0LA_0RB0RF_1LD0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11080_04 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_1LA0RA_0LB1LF_1RC0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_1RA0LA_0RB1RF_1LC0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11080_05 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_1LA0RA_0LB1LF_1RC1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_1RA0LA_0RB1RF_1LC1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11080_06 : ~halts (TM_from_str "1RB1RC_1LA1LE_1RD0LD_1RE1LA_0RG0LF_0LD0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=101101 d1a=101 *)
Lemma sbc7_11080_07 : ~halts (TM_from_str "1RB1RC_1LA1LE_1RE0RD_1LE---_0LF0RA_1LG1LF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1LE0LD_1RE---_0RF0LA_1RG1RF_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11080_08 : ~halts (TM_from_str "1RB1RC_1LA1LE_1RG1RD_1LE---_0LC0RF_0RG0LD_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11080_09 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RA0RD_1LE0RG_1RB0LB_1RA0LE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11080_10 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RA0RD_1LE0RG_1RB0LB_1RA0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11080_11 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RE0RD_0LE---_0LF0RG_1RG1LE_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11080_12 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RE1RD_1RE---_0LF0RG_1RG1LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11080_13 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RF0LD_0LG0RE_1RC---_1LG1LE_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_0LF0RD_0RG0LE_1LC---_1RG1RE_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_11080_14 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RF0RD_0LE0RA_1LF---_1RA0LG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
