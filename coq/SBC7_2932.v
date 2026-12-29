(* SBC7_2932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2932_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RC_0RF1LG_0RB0LC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2932_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RE_0RF0LC_0RB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2932_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RE_0RF0LG_0RB0LC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2932_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RE_0RF0LG_0RB0LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2932_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RE_0RF1LG_0RB0LC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2932_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RE_0RF1LG_0RB0LC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2932_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RE_0RF1LG_0RB0LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2932_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LF0LE_0RB0RG_0LE0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2932_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_0LE1RD_0RC1LA_0LA---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2932_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_0LE1RD_0RC1LA_0LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2932_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_0LE1RD_1RA1LA_0LA---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2932_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_0LE1RD_1RA1LA_0LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_2932_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_1LE0RE_0LC1RA_0RG---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;0;0] [1;1;1;0;0;0] [1;0;1;0;1;0] [1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_2932_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_1LE0RE_0LC1RA_0RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;0;0] [1;1;1;0;0;0] [1;0;1;0;1;0] [1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_2932_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RA_0LB0RF_1LD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LA_0RB0LF_1RD0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
