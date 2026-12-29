(* SBC7_2352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2352_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2352_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2352_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LF1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2352_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LG1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2352_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB1RF_0LA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2352_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB1RF_0LA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2352_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB1RF_0LG0LF_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2352_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1LG_0RF0RE_1LC1RB_1LG---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1RG_0LF0LE_1RC1LB_1RG---_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2352_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1RF_1LA1RE_0LF---_0RG1RD_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2352_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1RF_1LA1RE_0LF---_0RG1RD_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2352_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1RG_0RF1LE_1LC0RF_1LA0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1LG_0LF1RE_1RC0LF_1RA0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2352_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1RG_0RF1LE_1LC0RF_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1LG_0LF1RE_1RC0LF_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2352_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1RG_1RF1LE_1LC1RF_0RE1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1LG_1LF1RE_1RC1LF_0LE1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2352_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD0LE_0LE---_0RF1LG_1LB0RA_1RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2352_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD0LE_1LB---_0RG1LF_1RG1LB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
