(* SBC7_11018.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11018) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_00 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1LF0LC_1RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_01 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1LF0LC_1RA1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_02 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1LF0LC_1RA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_03 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1RC0LC_1RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_04 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1RC0LC_1RA1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_05 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1RC0LC_1RA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_06 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1RE0LC_1RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_07 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1RE0LC_1RA1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_08 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1RE0LC_1RA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_09 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1RF0LC_1RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11018_10 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1RF0LC_1RA1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_11 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1LF_1RF0LC_1RA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_12 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_0RF0LC_1RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_13 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_0RF0LC_1RA1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11018_14 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_0RF0LC_1RA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
