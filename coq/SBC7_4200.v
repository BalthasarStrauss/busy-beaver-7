(* SBC7_4200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4200_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RE_1LC0LE_1RF1LA_0LE0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_4200_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1LB_1RE---_1LA1LG_0LE0LE_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1RB_1LE---_1RA1RG_0RE0RE_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4200_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1LC1RE_1LA0RA_0LA0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4200_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1RE0LC_1LA0RA_0LA0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4200_04 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1RE0LF_1LA0RA_0LA0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4200_05 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1RE0LF_1LA0RA_0LD0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4200_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1RE0LF_1RF0RA_1LD1LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4200_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1RE1RE_1LA0RA_0LA0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4200_08 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1RE1RF_1LA0RA_0LA0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4200_09 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE1RA_0LA1LC_0LC1LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4200_10 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE1RA_0LA1LC_0LC1LE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4200_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE1RA_0LA1LC_0LC1LE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4200_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE1RA_0LA1LC_1LE1LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_4200_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE1RA_0LA1LC_1LE1LE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4200_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RC_1LD1RE_---1LF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LC_1RD1LE_---1RF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
