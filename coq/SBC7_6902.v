(* SBC7_6902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6902_00 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD---_1RF1LE_0RE1LC_0RA0RF_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6902_01 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD0LE_1RF1LC_0RA---_0RA0RF_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_6902_02 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD0LF_1RE0RC_1LB0RA_1LC---_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6902_03 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD0RE_1RF1LC_---1LA_0RA0RF_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6902_04 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD1LE_1RF1LC_0LD---_0RA0RF_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6902_05 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD1LE_1RF1LC_0RD---_0RA0RF_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6902_06 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD1RE_0LG1LC_---1LF_0RA0LD_1RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6902_07 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD1RE_1RF1LC_---1LD_0RA0RF_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6902_08 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD0LA_0LE0LC_1LF---_1RG1LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_6902_09 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD0RC_0RE0LF_1LA1RA_0LB0LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6902_10 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD0RF_0LE0LE_1LB0LA_1RE---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6902_11 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD1LA_1LE0LF_0LB1RG_0RB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RD_0LD1RA_1RE0RF_0RB1LG_0LB0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111100 d1a=1111 *)
Lemma sbc7_6902_12 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_0LG0LE_0RF0LF_0LB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RD_1RB0LA_0RG0RE_0LF0RF_0RB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_6902_13 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_1RC0RE_0LD0LF_1LE---_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_6902_14 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_1RC0RE_0LD0LF_1LE---_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.
