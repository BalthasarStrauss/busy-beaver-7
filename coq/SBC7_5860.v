(* SBC7_5860.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5860) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5860_00 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LA0LG_1LF---_1RD1RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5860_01 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LA0RB_1LF---_0RG0RD_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5860_02 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LA0RB_1LF0LC_0RE0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5860_03 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LE0LD_0LF0LF_1LB1LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1LA_0RE0RD_0RF0RF_1RB1RC_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5860_04 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LE0LD_0LF0LF_1LB1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1LA_0RE0RD_0RF0RF_1RB1RC_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5860_05 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LE0LD_0LF0RD_1LB1LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1LA_0RE0RD_0RF0LD_1RB1RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5860_06 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LE0LD_0LF0RD_1LB1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1LA_0RE0RD_0RF0LD_1RB1RC_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5860_07 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LE0LD_1RD0LF_1LB1LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1LA_0RE0RD_1LD0RF_1RB1RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5860_08 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RB_1LA0LD_0RB0LF_1RC---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_5860_09 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RE_0LE1RA_1RB0LF_1LE1LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5860_10 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_0LA0RB_0LC---_0RD0LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5860_11 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_0LA0RB_0LC---_0RD0LG_0LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5860_12 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_0LA0RB_0LC---_0RD0LG_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5860_13 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_0LA0RB_0LC---_0RD0RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5860_14 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_0LA0RB_0LC---_0RD0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
