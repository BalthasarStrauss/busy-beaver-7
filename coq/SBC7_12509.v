(* SBC7_12509.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12509) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12509_00 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1LF_1RF0LE_0RF0RC_0LC0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12509_01 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1LF_1RF0LE_0RF1RB_0LC0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_12509_02 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RA_---0LE_1RB0LF_1LE1LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1LA_---0RE_1LB0RF_1RE1RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12509_03 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RC_1RF0LE_0RF0RC_0LC0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12509_04 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RE_1RF0LE_0RF0RC_0LC0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12509_05 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD0LF_0LE0RA_0RA0LF_1LC1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12509_06 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD0LF_0LE0RA_0RD1LC_1LC1RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12509_07 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD0LF_0LE0RD_0RA0LF_1LC1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12509_08 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD0LF_1LB0RA_0RA0LF_1LC1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_12509_09 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD0LF_1LE1LB_0RA0LF_1RG0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12509_10 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1LE_1LB1RA_0RD0LF_1LG---_0LB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=01 d1a=1 *)
Lemma sbc7_12509_11 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD---_1RF1LE_1LD1LA_1RA0RB_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=01 d1a=1 *)
Lemma sbc7_12509_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD---_1RF1LE_1LD1LA_1RA0RB_1RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_12509_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LE_1LA0RE_1LB1LC_0RA---_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12509_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LE_1RE1LC_0RA1LD_0LC0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
