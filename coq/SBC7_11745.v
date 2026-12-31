(* SBC7_11745.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11745) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_11745_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA1LG_0RF---_1LE1RC_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_11745_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA1LG_0RF---_1LG1RC_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_11745_02 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA1LG_0RF---_1RC0LE_0LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_11745_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA1LG_0RF---_1RC0LE_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_11745_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA1LG_0RF---_1RC1RC_0LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_11745_05 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA1LG_0RF---_1RC1RC_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_11745_06 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC0LE_0RF1LG_1LG1RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_11745_07 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC1LG_0RF---_1LE1RC_0LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_11745_08 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC1LG_0RF---_1LE1RC_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_11745_09 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC1LG_0RF---_1RC0LE_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_11745_10 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC1LG_0RF---_1RC1RC_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_11745_11 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC1LG_0RF---_1RC1RC_0LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11745_12 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC1LG_1RF---_0LG0RC_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11745_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RC0LD_1LE1LC_1RF1RA_0LE0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11745_14 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RC0LD_1LE1LC_1RF1RA_0LE1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
