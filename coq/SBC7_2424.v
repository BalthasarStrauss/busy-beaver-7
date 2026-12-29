(* SBC7_2424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2424_00 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LA1RD_0RE0RB_0RF0LC_1LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2424_01 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LA1RD_0RE0RB_0RF0LF_1LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_02 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LB1RD_0RE0RC_0RF0LF_1LG---_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_03 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LB1RD_0RE0RC_0RF0LF_1LG---_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_04 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LB1RD_0RE0RC_0RF0LF_1LG---_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_05 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LB1RD_0RE0RC_0RF0LG_1LG---_0LG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2424_06 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LB1RD_0RE0RC_0RF0RG_1LG---_0LG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_07 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LB1RD_0RE0RC_1RF0LG_0LE---_1LG1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_08 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LB1RD_0RE0RC_1RF0LG_1LE---_0LG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_09 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LB1RD_0RE0RC_1RF0LG_1LE---_1LG1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_10 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LB1RD_1RE0RC_0RF0LF_0LF1LG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_11 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1RC0LE_---1LF_0LA1LA_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_12 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1RC0LE_---1LF_0LG1LA_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_13 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1RC0LE_---1LF_0RC1LA_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2424_14 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1RC0LE_---1LF_1LA0RE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
