(* SBC7_14683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14683_00 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LE0LD_0RC0LG_1LA1RG_1RC0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14683_01 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1RE0LG_1LE1LA_1RC0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14683_02 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1RE1LG_1LE1LA_1RC0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14683_03 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB1RD_1LF1LE_1RC0LD_1LE1RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14683_04 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD0LD_1LC1LE_0RE0LF_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14683_05 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LC1RB_---1RA_0RA0RG_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14683_06 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LC1RB_---1RA_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14683_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LC1RB_---1RA_0RG0LB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14683_08 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LC1RB_---1RA_0RG0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14683_09 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LC1RB_---1RA_1LB0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14683_10 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE1LD_1RA0LB_1RA0RE_0LD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14683_11 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE1LD_1RA0LB_1RA0RE_0LD1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14683_12 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RF0LD_1LE---_1RB0LG_0RE0LF_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14683_13 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RF0LD_1LE---_1RB0LG_0RE0LF_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14683_14 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LD0LC_1LE1LG_0LF---_0RA0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LG_0RD0RC_1RE1RG_0RF---_0LA0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
