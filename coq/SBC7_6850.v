(* SBC7_6850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6850_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LC0LB_0LE1LD_1RF1RA_1RE---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6850_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LC0LD_0LE1LD_1RF1RA_1RE---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6850_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RE_0RG0LE_0RF1LF_0LA0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1001 d1a=1 *)
Lemma sbc7_6850_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RE_1LA1LB_0RF1RA_0LD0LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LE_1RA1RB_0LF1LA_0RD0RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1001 d1a=1 *)
Lemma sbc7_6850_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RE_1LA1LB_0RF1RA_1RD0LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LE_1RA1RB_0LF1LA_1LD0RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6850_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD---_0RE1LF_1LA1RE_1RE0LG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6850_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0LE_1LC1RF_0LF1LE_1RC1RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6850_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RF_1LE0RB_1LC0LE_0RA0LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6850_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RF_1LE0RB_1LC0LE_0RA0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6850_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD1LF_0RE0LB_1LF1RA_1LA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6850_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD1LF_0RE0LB_1LF1RA_1LA1LE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_6850_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD1RA_1LE0RB_0LF1LD_1LB1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RD_1LD1LA_1RE0LB_0RF1RD_1RB1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6850_12 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LC1RD_0LB---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6850_13 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LC1RD_1LB---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_6850_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LC1RD_1RE---_1LF0RB_1LA0LA_0LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
