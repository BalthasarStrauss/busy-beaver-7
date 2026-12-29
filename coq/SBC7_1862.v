(* SBC7_1862.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1862) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1862_00 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LD1LA_1RE0LF_1LC1RE_0RG0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LD_0RD1RA_1LE0RF_1RC1LE_0LG0LF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1862_01 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LD1LC_1RA1RE_0LB0RF_1RD0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1862_02 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LD1LC_1RA1RE_0LB0RF_1RD1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1862_03 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LD1LC_1RA1RE_0LG0RF_1RD0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1862_04 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LD1LC_1RA1RE_0RG0RF_1RD0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1862_05 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LD1LC_1RA1RE_0RG0RF_1RD0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1862_06 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LD1LC_1RA1RE_1RA0RF_1RD0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1862_07 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LD1LC_1RA1RE_1RA0RF_1RD1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1862_08 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LD1LC_1RA1RE_1RG0RF_1RD0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_1862_09 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LE0LD_1RE1LA_1RF0RG_1RB0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_1862_10 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LE0LD_1RE1LA_1RF1RG_1RB0RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_1862_11 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LE0LD_1RE1LA_1RF1RG_1RB0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1862_12 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LF0RD_1RE1LE_1LC0RG_1LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LD_0RF0LD_1LE1RE_1RC0LG_1RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1862_13 : ~halts (TM_from_str "1RB0LC_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1862_14 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1LC_1RG1RE_0RF0RG_0LG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
