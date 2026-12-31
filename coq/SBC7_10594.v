(* SBC7_10594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10594_00 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD1RG_1LE0RB_1RE0LF_0LA1LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10594_01 : ~halts (TM_from_str "1RB1RA_1RC1LA_1LD0RF_1RC0LE_1LC0LD_1LA0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1RD0LF_1LC0RE_1RC0RD_1RA0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10594_02 : ~halts (TM_from_str "1RB1RA_1RC1LA_1LD0RG_0LF0LE_1LC0LD_0RB---_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1RD0LG_0RF0RE_1RC0RD_0LB---_1RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10594_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LB1RD_1RE0RC_1RF0LG_0LE---_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10594_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LE---_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10594_05 : ~halts (TM_from_str "1RB1RA_1RC1LC_1LD1RF_1LE0LE_0LF0LD_1LA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RC_1RD1LF_1RE0RE_0RF0RD_1RA0LG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10594_06 : ~halts (TM_from_str "1RB1RA_1RC1LD_0LD1RF_1RE0LD_1LB0RC_0RA0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10594_07 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LD1RG_1RD0LE_1RF0LB_1RA1LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10594_08 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD0RG_1LE0RB_1RE0LF_0LA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10594_09 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD1RE_0LB---_0RG0LF_1RG0LB_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10594_10 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD1RE_0LB---_0RG1LF_1RA0RB_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10594_11 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD1RE_0LB---_0RG1LF_1RA0RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10594_12 : ~halts (TM_from_str "1RB1RA_1RC1LF_0LC1RD_1RE---_1LF0RB_1RF0LG_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_10594_13 : ~halts (TM_from_str "1RB1RA_1RC1LF_1LD0RA_1LE0LD_0LA0LB_1LD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RF_1RD0LA_1RE0RD_0RA0RB_1RD0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10594_14 : ~halts (TM_from_str "1RB1RA_1RC1LF_1RD1RC_0RE0RB_1RF0LE_0LG---_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
