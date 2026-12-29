(* SBC7_1908.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1908) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1908_00 : ~halts (TM_from_str "1RB0LC_0RC0RD_0LD1RG_1RE1LF_0RF0LB_1LC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_0RD1LG_1LE1RF_0LF0RB_1RC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1908_01 : ~halts (TM_from_str "1RB0LC_0RC0RD_0LD1RG_1RE1LF_0RF0LB_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_0RD1LG_1LE1RF_0LF0RB_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_1908_02 : ~halts (TM_from_str "1RB0LC_0RC0RD_0LD1RG_1RE1LG_1RF---_1RC1RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1908_03 : ~halts (TM_from_str "1RB0LC_0RC0RD_0RD0LD_1LE0RG_0LF---_0LA0LG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1908_04 : ~halts (TM_from_str "1RB0LC_0RC0RD_0RD0RA_0LE0RC_1LF0RF_1LG---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1908_05 : ~halts (TM_from_str "1RB0LC_0RC0RD_0RD0RA_0LE0RC_1LF1RB_1LG---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1908_06 : ~halts (TM_from_str "1RB0LC_0RC0RD_0RD0RA_0LE0RC_1LF1RB_1LG---_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1908_07 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE0LC_1RF0RG_1LA0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1908_08 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE0LC_1RF0RG_1LD0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1908_09 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE0LF_1RF0RG_1LA0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1908_10 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE0LF_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1908_11 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE0LF_1RF0RG_1LC0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1908_12 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE1LB_1RF0RG_1LA0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1908_13 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE1LB_1RF0RG_1LC0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1908_14 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE1RF_1RF0RG_1RC0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
