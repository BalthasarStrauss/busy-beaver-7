(* SBC7_4516.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4516) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4516_00 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RA_1RG1LE_1LC0RF_0LD1LG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0RD1LA_1LG1RE_1RC0LF_0RD1RG_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4516_01 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RA_1RG1LE_1LC0RF_0LD1RG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0RD1LA_1LG1RE_1RC0LF_0RD1LG_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4516_02 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RB_0LA1RE_1LD0RF_1LD0RA_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4516_03 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_0LE1LD_1RB1RF_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4516_04 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_0LE1LD_1RE1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4516_05 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_1RF1LE_1LC0RC_0RE0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0RD1LF_1LF1RE_1RC0LC_0LE0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4516_06 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LA_1LE0RE_0LF1RC_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4516_07 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LG_1LE1LB_0LF0RA_1RC1LD_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RG_1RE1RB_0RF0LA_1LC1RD_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4516_08 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LG_1LE1LB_0LF0RA_1RC1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RG_1RE1RB_0RF0LA_1LC1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=111 d1a=- *)
Lemma sbc7_4516_09 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RA_1RE0RG_1RF0LA_1LE0RG_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=111 d1a=- *)
Lemma sbc7_4516_10 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RA_1RE1RB_1RF0LA_1LE0RG_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4516_11 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_0RE0RA_1RF1LG_0LA0RC_1LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=00 d1a=1 *)
Lemma sbc7_4516_12 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_1RE1RC_1RF0LA_1LG0RC_0LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [0;0] [1;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=00 d1a=1 *)
Lemma sbc7_4516_13 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_1RE1RC_1RF1RF_1LG0RC_0LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [0;0] [1;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4516_14 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1LF_1LC0RE_1RD1RE_1LG1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD1RF_1RC0LE_1LD1LE_1RG1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
