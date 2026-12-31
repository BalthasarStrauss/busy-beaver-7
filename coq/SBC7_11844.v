(* SBC7_11844.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11844) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=101 d1=111 d1a=11 *)
Lemma sbc7_11844_00 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RF0LC_---0RC_0LC1RG_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101 d1=111 d1a=11 *)
Lemma sbc7_11844_01 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RF0LC_---0RC_0LG1RG_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=111 d1a=111 *)
Lemma sbc7_11844_02 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RF0LC_---0RC_1LF1RG_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=11 qR=11 d0=10111 d1=11111 d1a=11 *)
Lemma sbc7_11844_03 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RF0LC_---1RF_0LB1RG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1;1] [1;1] [1;1;1;1] [1;1] [1;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11844_04 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RG0LC_---1RF_0RD0RC_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11844_05 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RG0LC_---1RF_0RD0RC_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11844_06 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RG0LC_---1RF_0RD0RC_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_11844_07 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0RE_0LE---_1RG0LF_1LE1LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_11844_08 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0RE_1LE---_1RG0LF_1LE1LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_11844_09 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0RE_1LE1LB_1RF0LD_0RA0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11844_10 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD1LE_0LE---_0RG0LF_1RG1LB_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11844_11 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD1LE_0LE---_0RG0LF_1RG1LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11844_12 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD1LE_0LE1LF_0RG0LB_---0RA_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_11844_13 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD0RF_1LE1LA_1RG0RB_1RA1RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11844_14 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD1LE_1RG1LC_0RF---_0LD0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
