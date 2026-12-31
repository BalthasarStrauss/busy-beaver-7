(* SBC7_10455.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10455) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10455_00 : ~halts (TM_from_str "1RB1RA_0LC0LC_0RE1LD_1RE0LA_1LA0RF_1RG---_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10455_01 : ~halts (TM_from_str "1RB1RA_0LC0LC_0RF1LD_0LE0RC_1RF1LA_1RG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010110 d1a=01011 *)
Lemma sbc7_10455_02 : ~halts (TM_from_str "1RB1RA_0LC0LC_1RD1LD_0LE0RF_1RC1LA_1RG0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10455_03 : ~halts (TM_from_str "1RB1RA_0LC0LC_1RE1LD_1LB1RB_0RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10455_04 : ~halts (TM_from_str "1RB1RA_0LC0LC_1RE1LD_1LB1RB_1RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10455_05 : ~halts (TM_from_str "1RB1RA_0LC0LD_0RE1LD_1RE0LA_0LA0RF_1RG---_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10455_06 : ~halts (TM_from_str "1RB1RA_0LC0LD_0RE1LD_1RE0LA_0LG0RF_1RG---_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10455_07 : ~halts (TM_from_str "1RB1RA_0LC0LD_1RE1LA_1RC1LB_0LE1RF_1RG---_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10455_08 : ~halts (TM_from_str "1RB1RA_0LC0LD_1RE1LA_1RC1LB_1RF0RG_1LB0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10455_09 : ~halts (TM_from_str "1RB1RA_0LC0LD_1RE1LA_1RC1LB_1RF1RG_1LB0RC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10455_10 : ~halts (TM_from_str "1RB1RA_0LC0LD_1RE1LA_1RG1LB_1RF---_1LB0RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10455_11 : ~halts (TM_from_str "1RB1RA_0LC0LD_1RE1LD_1LB1RB_0RF0RE_0RA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10455_12 : ~halts (TM_from_str "1RB1RA_0LC0LF_0RD0RB_0LE0RG_1LF0RC_1RD0LA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10455_13 : ~halts (TM_from_str "1RB1RA_0LC0LF_0RG1RD_1RE---_1LB0RC_1RC1LG_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_10455_14 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RE0LD_1LB0RC_0RA1LF_0LC1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0RF_1LE0RD_1RB0LC_0LA1RF_0RC1LG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
