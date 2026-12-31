(* SBC7_8313.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8313) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_00 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_01 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_02 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_03 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_04 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8313_05 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8313_06 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_07 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_08 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_09 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_10 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_11 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_12 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_13 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8313_14 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
