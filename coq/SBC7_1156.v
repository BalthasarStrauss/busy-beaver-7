(* SBC7_1156.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1156) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1156_00 : ~halts (TM_from_str "1RB0LA_1LC1LG_1RD0LB_0LA0RE_1RF1LG_0RD0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1156_01 : ~halts (TM_from_str "1RB0LA_1LC1LG_1RD0LB_0LA0RE_1RF1RA_0RD0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1156_02 : ~halts (TM_from_str "1RB0LA_1LC1RA_1RF1LD_0RE0RB_0LB0LE_1RD0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1156_03 : ~halts (TM_from_str "1RB0LA_1LC1RC_0RD0LD_0LE0LA_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1156_04 : ~halts (TM_from_str "1RB0LA_1LC1RC_0RF1LD_1LE---_1RF1RA_1LE0RG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1156_05 : ~halts (TM_from_str "1RB0LA_1LC1RC_1LE0RD_0RF0LC_1RF0LA_1LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_1156_06 : ~halts (TM_from_str "1RB0LA_1LC1RC_1RE0LD_1LA0LG_---0RF_1RA0RB_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [1;0;1;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1156_07 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LE0RD_0RF0LC_1LA1RE_1RG---_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1156_08 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RE0LD_1RC0LA_0LA1RF_0RG---_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1156_09 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RG0LD_1RE0LA_0RF---_0LA1RC_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101001 d1a=- *)
Lemma sbc7_1156_10 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LG0LD_1LE0RE_1RF0RG_---1RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1RG0RD_1RE0LE_1LF0LG_---1LG_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1156_11 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RA0RB_1RE1RG_1LF0LE_0LC1LF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1156_12 : ~halts (TM_from_str "1RB0LA_1LC1RE_---1LD_0RB1RE_0RG0LF_1LA1LA_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1156_13 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LD0LD_0LE0LA_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1156_14 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LD0LD_0LE0LE_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
