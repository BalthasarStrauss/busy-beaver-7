(* SBC7_10783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10783_00 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA1LD_1RE0LC_1RF0LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10783_01 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LC0LD_1LE1LC_1RF1RE_0RG1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10783_02 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LC0LD_1LE1LC_1RF1RE_1RG1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10783_03 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD---_1RD0LE_0RF1LG_1LD0RA_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10783_04 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LA_1LA0LD_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10783_05 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LA_1LA0LD_1RF0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10783_06 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LA_1LA0LD_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10783_07 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LA_1LA0LD_1RF1RA_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10783_08 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LA_1LA0LD_1RF1RF_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10783_09 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LA_1LA0LD_1RF1RG_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10783_10 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LB_1RB0LC_1RF0LC_0RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10783_11 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LB_1RB0LC_1RF0RG_0RB0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10783_12 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LB_1RB0LC_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10783_13 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LB_1RB0LC_1RF1RA_0RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10783_14 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0LB_1RB0LC_1RF1RA_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
