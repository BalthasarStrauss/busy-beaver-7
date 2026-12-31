(* SBC7_11035.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11035) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11035_00 : ~halts (TM_from_str "1RB1RC_1LA0LB_0RG0LD_1RF1LE_0LD1RB_0RA---_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11035_01 : ~halts (TM_from_str "1RB1RC_1LA0LB_1LG0RD_1RE---_1LF0LE_1RG0LE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11035_02 : ~halts (TM_from_str "1RB1RC_1LA0LC_0LF0RD_0RE0LE_1LC1RB_0LA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0RC_0RF0LD_0LE0RE_1RC1LB_0RA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11035_03 : ~halts (TM_from_str "1RB1RC_1LA0LC_0LF1LD_1RE0LB_1RA0RC_0RG1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11035_04 : ~halts (TM_from_str "1RB1RC_1LA0LC_0LG1LD_1RE0LB_1RA0RF_0RE---_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11035_05 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RD1LD_0LG0RE_0RA0RF_0LB---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11035_06 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RD1LD_0LG0RE_0RA0RF_0LB---_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11035_07 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RD1RD_0LE0RF_1RF1LD_0RA1LG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11035_08 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RD1RD_0LE0RG_1RG1LF_0LE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11035_09 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RE1RD_1LE---_0LG0RF_0RA0LD_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11035_10 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RE1RD_1LE---_0LG0RF_0RA0LD_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11035_11 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RE1RD_1RE---_0LF0RG_1RG1LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=01 *)
Lemma sbc7_11035_12 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RF1LD_---0LE_1LF0LB_1RG0LG_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=01 *)
Lemma sbc7_11035_13 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RF1LD_---0LE_1LF0LB_1RG0LG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_11035_14 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RF1LD_0LE0RE_1RF1LA_1RG---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.
