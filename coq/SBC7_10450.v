(* SBC7_10450.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10450) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10450_00 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD1RF_1LE0LD_1RC0RA_1LC0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD1LF_1RE0RD_1LC0LA_1RC0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10450_01 : ~halts (TM_from_str "1RB1RA_0LB0LC_1LD0RA_1RE0LA_1RG0RF_0RE---_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10450_02 : ~halts (TM_from_str "1RB1RA_0LB0LC_1LD1LD_1RE0LA_1RG0RF_0RE---_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10450_03 : ~halts (TM_from_str "1RB1RA_0LB0LC_1LD1LD_1RE0LA_1RG0RF_0RE---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_10450_04 : ~halts (TM_from_str "1RB1RA_0LB1RC_0RD---_1RE1RF_1LF0LG_0RA0LE_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10450_05 : ~halts (TM_from_str "1RB1RA_0LC---_0LF1LD_0LE0LC_1LF0RC_0RG0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC---_0RF1RD_0RE0RC_1RF0LC_0LG0RA_1LE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10450_06 : ~halts (TM_from_str "1RB1RA_0LC---_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10450_07 : ~halts (TM_from_str "1RB1RA_0LC---_0RD0LD_1LE1RG_0LF0RC_1RC1LE_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10450_08 : ~halts (TM_from_str "1RB1RA_0LC---_0RD1LD_0LE0RF_1RF1LD_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10450_09 : ~halts (TM_from_str "1RB1RA_0LC---_0RD1LD_0LE0RF_1RF1RB_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10450_10 : ~halts (TM_from_str "1RB1RA_0LC---_0RD1RD_0LE0RF_1RF1LD_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10450_11 : ~halts (TM_from_str "1RB1RA_0LC---_0RE1LD_1RE0LG_1RF0RC_1RG0RA_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_10450_12 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1LD_1RE0LG_0RC0RC_1LC1RG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_10450_13 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1LD_1RE0LG_0RC0RC_1RG0LC_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10450_14 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1LD_1RE0LG_0RC0RC_1RG0LG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
