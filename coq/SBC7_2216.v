(* SBC7_2216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2216_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB1LF_1LB0RD_0LE0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1LB1RF_1RB0LD_0RE0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2216_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RE1LF_0RA0RB_1LG0LB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2216_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RE1LF_0RA0RB_1RG0LB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2216_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LE_0LE0LC_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2216_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LE_0RC1LD_1RF0RG_1RA---_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2216_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LE_1LB1LC_1RG0LF_---0RA_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RE_1RB1RC_1LG0RF_---0LA_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2216_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LE_1LB1LC_1RG0LF_---0RA_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RE_1RB1RC_1LG0RF_---0LA_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_2216_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LE_1LB1LC_1RG0LF_---0RA_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RE_1RB1RC_1LG0RF_---0LA_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2216_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LE_1LB1LC_1RG0LF_---0RG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RE_1RB1RC_1LG0RF_---0LG_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_2216_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LF_1LA0RG_0RF0RD_1LB0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111100 d1a=1111 *)
Lemma sbc7_2216_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LF_1LA0RG_0RF0RD_1LD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2216_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_0RB0LG_1RF0LG_1RB0RD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2216_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_0RB0LG_1RF1RA_0LE0RD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2216_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_0RB0LG_1RF1RA_1RB0RD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=110 d1a=- *)
Lemma sbc7_2216_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_1LE1LA_0RF0RD_1RA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
