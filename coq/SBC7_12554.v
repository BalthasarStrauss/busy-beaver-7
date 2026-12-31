(* SBC7_12554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12554_00 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_1LE0LD_1RE0RB_0LD0RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12554_01 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_1LE0LD_1RF0LD_0RF0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12554_02 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_1RE0LD_0LF0RB_1LD0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12554_03 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_1RE0LD_0LF0RB_1LD0RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12554_04 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_1RE0LD_0LF0RB_1LD0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12554_05 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_1RF0LE_1LD0LC_0RF0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12554_06 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_1RF0LE_1LD0LE_0RF0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12554_07 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1RE_1LB0LD_0RB0RG_0LA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD1LE_1RB0RD_0LB0LG_0RA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12554_08 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0LE_1LC0RF_1LC0LE_1RA0RD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12554_09 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0LE_1LC0RF_1LC0LE_1RA0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12554_10 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0LE_1LC0RF_1LC0LE_1RA0RF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12554_11 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0LE_1LE0RF_1LC0LE_1RA0RF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_12554_12 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0LG_1LE0RE_0RA0LB_0LD0RC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_12554_13 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0RB_1LE0RA_0LA0LD_0RE0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12554_14 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0RC_1LE0RB_1RC0LB_0RA0LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
