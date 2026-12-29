(* SBC7_6067.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6067) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6067_00 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD1LC_1LF0LE_0RC1RB_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD1RC_1RF0RE_0LC1LB_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6067_01 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD---_1LA0RE_0RF0LF_1LD1RG_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6067_02 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD1RA_0LA1LD_1LC0RC_---0RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_6067_03 : ~halts (TM_from_str "1RB0RE_1RC0RF_0RD---_0LE1RA_1LF1RC_0LG1LD_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_6067_04 : ~halts (TM_from_str "1RB0RE_1RC0RF_0RD---_0LE1RA_1LF1RC_0LG1LD_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_6067_05 : ~halts (TM_from_str "1RB0RE_1RC0RF_0RD---_0LE1RA_1LF1RC_0LG1LD_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_6067_06 : ~halts (TM_from_str "1RB0RE_1RC0RF_0RD---_0LE1RA_1LF1RC_0LG1LD_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6067_07 : ~halts (TM_from_str "1RB0RE_1RC0RF_0RD1LA_1LE1RB_0LB0RG_0LD---_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6067_08 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_0LA0RE_1RB0LF_1LG1RD_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD---_0RA0LE_1LB0RF_1RG1LD_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6067_09 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1LA0RE_0RF0LC_1LD1RG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6067_10 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1LA0RE_0RF0LF_1LD1RG_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6067_11 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1LE1LD_1RB0LG_0RA0LF_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD---_1RE1RD_1LB0RG_0LA0RF_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6067_12 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1LE1LD_1RB0LG_0RA1RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD---_1RE1RD_1LB0RG_0LA1LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6067_13 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1RF0LE_0RF0RC_0LC0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6067_14 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1RF0LE_0RF0RC_0LC0RG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
