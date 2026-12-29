(* SBC7_5959.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5959) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB0RA_1RG---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB0RE_1RG---_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB0RE_1RG---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB1LG_1RE0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB1LG_1RE0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB1LG_1RE1RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE0LC_---0RA_1RG0LB_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE0LC_---0RA_1RG0LC_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE0LC_---0RA_1RG1RA_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE0LC_---0RA_1RG1RA_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE0LC_1RB0RA_1RG---_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5959_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE0LC_1RB0RE_1RG---_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5959_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE0LF_---1LA_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1LE0RF_---1RA_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5959_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE0LF_---1LA_1LC1RG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1LE0RF_---1RA_1RC1LG_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5959_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0RD_0LF1LE_0LB---_0RG0RA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0LD_0RF1RE_0RB---_0LG0LA_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
