(* SBC7_12243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12243_00 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RA1LD_0LE0RB_1LB---_0LA0RE_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12243_01 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RA1LD_0LE0RB_1LB---_0RD1LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12243_02 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RF1RD_1LE---_1RF0LC_0LG0RA_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12243_03 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RF1RD_1LE0RC_1RF0LC_0LD0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12243_04 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RF1RD_1LE0RC_1RF0LC_0LD0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12243_05 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RF1RD_1LE0RC_1RF0LC_0LD0RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12243_06 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RF1RD_1LE0RC_1RF0LC_0LD0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12243_07 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RG0LD_0LE---_1RF1LB_1LA1LG_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_0LG0RD_0RE---_1LF1RB_1RA1RG_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12243_08 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1RC_1LE0LC_0RF0RA_---1RA_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12243_09 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1RC_1RD1RE_0RA0LB_1LE0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12243_10 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1RC_1RE0LB_0RA0LB_0RE0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12243_11 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1RC_1RE0LB_0RA0LB_1LB0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12243_12 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LE0RD_1LB0RF_1RF0LC_1LC0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12243_13 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LE0RD_1LB0RF_1RF0LC_1LC0RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_12243_14 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RA0LD_1LE0LG_0LC1RG_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.
