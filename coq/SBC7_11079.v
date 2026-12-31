(* SBC7_11079.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11079) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11079_00 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RA0RD_1LA0RG_1RA0LF_1RD0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11079_01 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RA0RD_1LA0RG_1RA0LF_1RD0LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11079_02 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RA1RD_1LE---_1RA0LF_1RG0LB_1RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11079_03 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RA1RD_1LE0RG_1RA0LF_1RB0LB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11079_04 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RA1RD_1LE1RG_1RA0LF_1RB0LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11079_05 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RD1LD_0RE0RA_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0LD1RD_0LE0LA_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11079_06 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RD1LD_0RE0RC_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0LD1RD_0LE0LC_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11079_07 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RD1LD_0RE0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0LD1RD_0LE0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11079_08 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RD1LD_1LC0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0LD1RD_1RC0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11079_09 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RE0RD_0LE---_0LF0RG_1RG1LE_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11079_10 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RE0RD_1LE---_0LF1RA_1LA1LG_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11079_11 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RE0RD_1LE---_0LF1RA_1LA1LG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11079_12 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RE1RD_1LE---_0LG0RF_0RA0LD_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11079_13 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RE1RD_1LE---_0LG0RF_0RA0LD_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11079_14 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RE1RD_1LE---_0LG0RF_0RA0LD_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
