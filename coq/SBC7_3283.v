(* SBC7_3283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3283_00 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LA0RF_0RC1RG_0RE1RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3283_01 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LA0RF_1RC0LE_0RG0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3283_02 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LA0RF_1RC1LD_0RG0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3283_03 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LA0RF_1RC1LD_0RG1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3283_04 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LA0RG_0RF1LD_1LD---_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3283_05 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LA1RF_0RC1LD_1RE0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3283_06 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LA1RF_0RC1LD_1RG0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3283_07 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LE0RF_1RB1RC_0RG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3283_08 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LE0RF_1RG1RC_0RG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3283_09 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LE0RG_1RF0LF_0RC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3283_10 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0RE0RG_0RC1LF_0LA---_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3283_11 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0RE0RG_1RC1LF_0LA---_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3283_12 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0RE0RG_1RC1LF_0LA---_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3283_13 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0RE0RG_1RC1LF_0LA---_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3283_14 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_1LE0RA_0RC1LF_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LA_1RE0LA_0LC1RF_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
