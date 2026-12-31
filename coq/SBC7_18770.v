(* SBC7_18770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18770_00 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RA_1LF0LA_0LE---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18770_01 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RA_1LF0LA_0LE---_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18770_02 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_0RB1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18770_03 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1LG---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18770_04 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1LG---_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18770_05 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1RB---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18770_06 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0RF_0LG---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18770_07 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD1LD_1LE1RA_0LF0RB_0LA---_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18770_08 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD---_1RE0LG_1RG1RF_0RD0RB_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_18770_09 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0RE_0LE0LF_1RD1RC_1LA1RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18770_10 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1LG_1LE1RA_0LA1RF_---0RA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18770_11 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RA_1RE0LG_1RC1LF_---0LD_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18770_12 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RA_1RE0LG_1RC1LF_---0LD_0RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18770_13 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD0RD_0RE0LA_1LA---_1LC1RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18770_14 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD0RD_0RE0LA_1LA---_1LC1RA_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
