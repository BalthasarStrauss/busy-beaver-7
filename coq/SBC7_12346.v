(* SBC7_12346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=100 d1a=- *)
Lemma sbc7_12346_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1LE1LB_0RF---_1RD1RA_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=100 d1a=- *)
Lemma sbc7_12346_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1LE1LB_0RF1LE_---1RA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12346_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1LE1LD_1RF---_---1RA_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12346_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1LE1LD_1RF---_---1RA_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12346_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LD_1RF0RB_0RE0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12346_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LD_1RF0RB_0RE1RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12346_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LD_1RF1RF_0RE0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12346_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LD_1RF1RF_0RE0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12346_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LF_0RD0RB_1RD0LF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_12346_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LB_---1LF_1RD1RA_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_12346_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LB_---1LF_1RD1RA_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_12346_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LB_---1LF_1RE1RA_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12346_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LD_0RA1RF_0LB0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12346_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LD_0RA1RF_0LB0RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12346_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LD_0RA1RF_1RB0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
