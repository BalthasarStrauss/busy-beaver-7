(* SBC7_11019.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11019) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_00 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1LF0LC_1RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_01 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1LF0LC_1RA1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_02 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1LF0LC_1RA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_03 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1RC0LC_1RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_04 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1RC0LC_1RA1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_05 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1RC0LC_1RA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_06 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1RE0LC_1RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_07 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1RE0LC_1RA1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_08 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1RE0LC_1RA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_09 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1RF0LC_1RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_10 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1RF0LC_1RA1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11019_11 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE1RF_1RF0LC_1RA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_11019_12 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RB_0RE---_1LF0LE_0LG1LE_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=010010 d1a=- *)
Lemma sbc7_11019_13 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RE_1LE0LA_0LF0LC_0RA0LF_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=010010 d1a=- *)
Lemma sbc7_11019_14 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RE_1LE0LA_0LF0LC_0RA1RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
