(* SBC7_2935.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2935) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2935_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_1LE0LD_1RC0LD_0RG---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2935_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_1LE0LD_1RC0LD_0RG---_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2935_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_1RE0LD_0LF0RA_0RC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2935_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_1RE0LD_1LF0RA_0RC0RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2935_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RE_0LE1RE_1LA1LA_0RB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2935_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RE_0LE1RE_1LA1LA_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2935_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RE_0LE1RE_1LA1LA_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2935_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RE_0LE1RE_1LA1LA_0RB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_2935_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RF_0LE0RA_1LA1LF_0RG---_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_2935_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RF_0LE0RA_1LA1RE_0RG---_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_2935_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RF_0LE0RA_1LA1RE_0RG---_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_2935_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RF_0LE0RA_1LA1RE_0RG---_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_2935_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RF_0LE0RA_1LA1RE_0RG---_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_2935_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RF_0LE0RA_1LA1RE_0RG---_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_2935_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RF_1RC1LE_1LG1LD_---1RA_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LF_1LC1RE_1RG1RD_---1LA_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
