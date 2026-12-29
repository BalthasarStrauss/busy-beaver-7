(* SBC7_1479.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1479) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_1479_00 : ~halts (TM_from_str "1RB0LB_0RC1RA_1RD0RG_1LA0LE_1LC1LF_1RE0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_1479_01 : ~halts (TM_from_str "1RB0LB_0RC1RB_0RD0RB_1RE0RA_0LF0LF_0LA0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] [0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1479_02 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA---_0RF0LA_0LA0RG_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1479_03 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA0RB_0RF1RA_---1RG_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1479_04 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA0RB_0RF1RA_---1RG_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1479_05 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA0RF_0RD0LA_0RC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1479_06 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA0RF_0RD0LA_0RC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1479_07 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA0RF_0RD0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1479_08 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA0RF_0RD1RG_0RC0LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1479_09 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD0LG_1LE0RA_1RC1LF_1LA---_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LC_0RD0RG_1RE0LA_1LC1RF_1RA---_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1479_10 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD0RE_1RE1LG_0RF---_1LC1RB_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1479_11 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1479_12 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD1LF_1LE0RA_0LA1LE_0RB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LC_0RD1RF_1RE0LA_0RA1RE_0LB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1479_13 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD1RE_1LA1LD_---0RF_0RA0RG_1RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1479_14 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD1RE_1LA1LD_---0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
