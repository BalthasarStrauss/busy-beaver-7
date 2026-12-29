(* SBC7_4140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4140_00 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB---_0LE1LD_1RE1RF_0LG0RG_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4140_01 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB---_1LG1RE_1RA0RD_1RD1LA_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4140_02 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RA_---1RE_1LF1RE_0LC1LG_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB0LA_---1LE_1RF1LE_0RC1RG_1LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4140_03 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RA_---1RE_1LF1RE_0LC1LG_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB0LA_---1LE_1RF1LE_0RC1RG_1LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4140_04 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4140_05 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA1RG_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4140_06 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RE_1LB0LD_1RF0RC_1RA1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4140_07 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_1LB0LD_1LF---_1RA0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_4140_08 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RG_0RA1RE_1RF---_1RC1LA_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4140_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD0RA_---1RE_0RG0LF_1LE1RF_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_4140_10 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD0RD_0RF0LE_0LC0LE_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4140_11 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD0RE_0LE1LD_1RF1RA_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4140_12 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD0RE_1LB0LD_1RF---_1RA0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4140_13 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD0RE_1LB0LD_1RF---_1RA1RG_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4140_14 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD1RE_1LB0LD_1LF---_1RA0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [1;0] 15000%N. Qed.
