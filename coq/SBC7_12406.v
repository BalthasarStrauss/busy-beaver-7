(* SBC7_12406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12406_00 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD0RD_1RE0LB_1RF---_0RA1LA_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12406_01 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD0RD_1RE0LB_1RF---_1LA0LC_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12406_02 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD1RC_1LF0LE_---1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12406_03 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD1RC_1RF0LE_---1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12406_04 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD1RD_1RE0LB_1RF---_0RA0LG_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12406_05 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD1RD_1RE0LB_1RF---_0RA0LG_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_12406_06 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LE0LD_0RD1RC_1RF1LB_0RA0RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_12406_07 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LF0RD_0RC1RE_1RD1RG_0LA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12406_08 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LF0RD_1RA0RE_0LC---_1LG0RG_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12406_09 : ~halts (TM_from_str "1RB1RG_1LC1LC_0RG0LD_1RE0LA_0RF---_1LA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12406_10 : ~halts (TM_from_str "1RB1RG_1LC1LC_1LD0LB_1RE1LD_0RA1RF_1RE0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12406_11 : ~halts (TM_from_str "1RB1RG_1LC1LC_1LD0LB_1RE1LD_1RA1RF_1RE0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12406_12 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RD0LB_1RE1LD_0RA1RF_1RE0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12406_13 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RD0LB_1RE1LD_1RA1RF_1RE0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12406_14 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE0LD_0LB0LD_1RF1RC_0RE0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [1;0;1] 15000%N. Qed.
