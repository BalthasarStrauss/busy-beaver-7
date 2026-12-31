(* SBC7_11855.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11855) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11855_00 : ~halts (TM_from_str "1RB1RE_1RC1RE_0LD---_0LE1LA_1RG1LF_0RA0LD_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11855_01 : ~halts (TM_from_str "1RB1RE_1RC1RE_0LD---_0RE1LA_1RG0LF_1LE1LG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11855_02 : ~halts (TM_from_str "1RB1RE_1RC1RE_0RD0RB_1LE0RA_0LF---_1LG0LF_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11855_03 : ~halts (TM_from_str "1RB1RE_1RC1RE_1LD0LE_1RF0LC_0RF0RG_1LG0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_11855_04 : ~halts (TM_from_str "1RB1RE_1RC1RE_1LD0RA_0LG1LC_1RF1LF_---0LC_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1RD0LA_0RG1RC_1LF1RF_---0RC_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=4 qL=0 qR=1 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_11855_05 : ~halts (TM_from_str "1RB1RE_1RC1RE_1LD0RF_1LA0LA_0LF0RA_1RG0LC_0LE---") c0.
Proof. solve_sbc7b_vm 25000%N 4%nat A C B [0] [1] [1;0;0] [1] [1;0;0;0;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1;1] [1;0;0;1] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11855_06 : ~halts (TM_from_str "1RB1RE_1RC1RE_1LD0RG_1LA1LE_---0RF_0LG0LC_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11855_07 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD1LE_1RG1LC_0RF---_0LD0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11855_08 : ~halts (TM_from_str "1RB1RE_1RC1RF_0RD0RB_1LE0RA_0LB0RC_0LG---_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_11855_09 : ~halts (TM_from_str "1RB1RE_1RC1RF_0RD0RB_1LE0RA_1LB---_1LG0LF_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11855_10 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0RG_1LA0LE_---1LD_1LA1RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11855_11 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0RG_1RF0LE_1LD1RC_1LC0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11855_12 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RE_1RF0LC_1LD0RG_1LE0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11855_13 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD---_0LE1RE_0RA0RF_0LG0RA_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11855_14 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD---_0LE1RE_0RA0RF_0LG0RD_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
