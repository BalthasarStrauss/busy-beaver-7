(* SBC7_2861.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2861) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_2861_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LC_1LG0LF_---1LB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2861_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LC_1LG0LF_---1LB_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2861_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LC_1LG0LF_---1LB_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2861_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LC_1LG0LF_---1LB_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_2861_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LG_1LG0LF_---1LB_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2861_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LG_1LG0LF_---1LB_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_2861_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RA_0RE1LG_1LF---_1RA1LA_1RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2861_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RA_1LE0LF_0LF0RB_1LA0LG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=- *)
Lemma sbc7_2861_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RA_1RE0LG_1RF---_0LA1RA_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1111 d1a=1 *)
Lemma sbc7_2861_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RA_1RE0LG_1RF---_1LA1RA_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_2861_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RA_1RE1LF_0LD---_1RF0LG_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2861_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RA_1RE1LF_0LF---_0RF0LG_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2861_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RA_1RE1LG_1RF---_1LA0RA_0RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_2861_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RB_1LE1LG_1LF1LB_0LA0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_0LD0LB_1RE1RG_1RF1RB_0RA0RE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2861_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE0LC_1LA0RF_1LA0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
