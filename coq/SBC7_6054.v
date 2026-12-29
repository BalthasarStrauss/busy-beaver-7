(* SBC7_6054.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6054) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_00 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_01 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_02 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_03 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_04 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_05 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_06 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_07 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_08 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_09 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_10 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_11 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6054_12 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6054_13 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LF1LA_1RG1LC_1RF1RG_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6054_14 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_1RA0LE_0RG1LF_1RG1LA_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
