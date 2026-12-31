(* SBC7_12327.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12327) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_12327_00 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RA1LD_0LE---_0LF1LA_1LC1RB_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB0LC_0LA1RD_0RE---_0RF1RA_1RC1LB_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_12327_01 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RD1LA_1RE0LC_1LF0RA_1RD0LE_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_12327_02 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RD1LA_1RE0LE_0LF0RA_0LA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_12327_03 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RD1LA_1RE0LE_0LF0RA_1LA1RF_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12327_04 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RD1LD_0LE0RA_1LF0RE_1RD0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12327_05 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RE1RD_1RE0LF_1LD0RA_1LD1LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12327_06 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RF1LD_0LE0RA_1RC0LC_0LA1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12327_07 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RF1LD_0LE0RA_1RC0LC_1LD1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12327_08 : ~halts (TM_from_str "1RB1RG_1LB0RC_1RD1LD_0LE0LE_0LF0RA_1LA1LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB0LC_1LD1RD_0RE0RE_0RF0LA_1RA1RE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12327_09 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD0LE_0RA1LB_0LF---_1RD1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD0RE_0LA1RB_0RF---_1LD1LF_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12327_10 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD1LE_0RA1LB_1LF---_1RA1RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD1RE_0LA1RB_1RF---_1LA1LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_12327_11 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD1RG_1LE0LC_1LF0LA_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD1LG_1RE0RC_1RF0RA_0LA0LC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12327_12 : ~halts (TM_from_str "1RB1RG_1LB1RC_0LD1RC_1LF0LE_---1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12327_13 : ~halts (TM_from_str "1RB1RG_1LB1RC_0LD1RC_1RF0LE_---1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12327_14 : ~halts (TM_from_str "1RB1RG_1LB1RC_1LD0LB_1RF1LE_0LC1LF_0RA0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
