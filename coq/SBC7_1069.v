(* SBC7_1069.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1069) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1069_00 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RC_1RE1LD_1RA0LF_0RA0RG_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1069_01 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LC_0RE0RC_1LF1RB_0LG0LA_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_1069_02 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LD_1RE0RA_1LB0RC_1LG0LF_0LE1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1069_03 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LE_1LE0RE_1LB1RC_0LC0LG_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0LD0RE_1RE0LE_1RB1LC_0RC0RG_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1069_04 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LF_1LE1RG_0LB0RC_1LE0RA_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_1069_05 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LF_1RE0RC_1LE1RB_0LG0LC_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011101 d1a=- *)
Lemma sbc7_1069_06 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RB_0LE0RA_0LB0LF_1LE0LG_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_1069_07 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RB_0LE1RA_0LB0LF_1LE0LG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=100101 d1a=101 *)
Lemma sbc7_1069_08 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RB_0LE1RA_0LB0RA_1LG0LE_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1069_09 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RB_1RE0LE_1LD1RA_0LG1RC_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1069_10 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RC_1RE0LF_1LD0RA_0LG0RB_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1069_11 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_0LE1LE_1LF1LC_1RB0LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1069_12 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_0LE1LE_1LF1LC_1RB0LE_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_1069_13 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1LC0LE_1LF0RB_0LG0LD_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_1069_14 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1LD_0RE1RD_1LA0RC_1LB0LG_1LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.
