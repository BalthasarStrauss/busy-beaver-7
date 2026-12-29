(* SBC7_6131.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6131) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6131_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD0RB_0LE0LC_1RA1RG_0RB1RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_6131_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD0RB_1LA0LF_1RD0RE_1LB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6131_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LB_1RE0LA_1LG1RF_0RD0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6131_03 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LB_1RE0LA_1LG1RF_0RD0RB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=010010 d1a=- *)
Lemma sbc7_6131_04 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_0LE0LG_1RF0LB_1RA0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_1RD1RC_0RE0RG_1LF0RB_1LA0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_6131_05 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LD_0LE0LC_1RA0RG_0RB0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6131_06 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LD_0LE0LC_1RA0RG_0RB1LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_6131_07 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LD_0LE0LC_1RA0RG_0RB1RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6131_08 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LD_0LE0LC_1RA1RC_0RB0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_6131_09 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LD_0LE0LC_1RA1RG_0RB0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6131_10 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LD_0LE0LC_1RA1RG_0RB1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_6131_11 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LD_0LE0LC_1RA1RG_0RB1RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_6131_12 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LD_1LA0LF_1RD0RE_1LB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6131_13 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1RC_1RB0LC_1RA0LC_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6131_14 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1RC_1RB0LC_1RA0LC_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
