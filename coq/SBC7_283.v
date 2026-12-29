(* SBC7_283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=101101 d1a=1011 *)
Lemma sbc7_283_00 : ~halts (TM_from_str "1RB---_0LC1RF_1RF0LD_1RA0LE_1LB0RC_1RG0RG_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_283_01 : ~halts (TM_from_str "1RB---_0LC1RG_0LE0RD_1LE0RG_1LF0LD_1LA1LF_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_283_02 : ~halts (TM_from_str "1RB---_0LC1RG_0LF0RD_0RE0LB_1LC1RD_1RD1LE_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0RF0LD_0LE0RB_1RC1LD_1LD1RE_1RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_283_03 : ~halts (TM_from_str "1RB---_0LC1RG_0LF1LD_1RE0LD_1LC0RB_0RA0RE_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_283_04 : ~halts (TM_from_str "1RB---_0LC1RG_0RE0RD_0RB0LE_1LF0RA_0LG0RD_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_283_05 : ~halts (TM_from_str "1RB---_0LC1RG_0RE0RD_1RC1RA_1LF0RG_1LG0RG_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_283_06 : ~halts (TM_from_str "1RB---_0LC1RG_0RE0RD_1RC1RA_1LF0RG_1LG1LC_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_283_07 : ~halts (TM_from_str "1RB---_0LC1RG_1LA0LD_0LE0RD_0RF1RE_1LB0RG_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_283_08 : ~halts (TM_from_str "1RB---_0LC1RG_1LA0LD_0RE0RF_1LF0RG_1LB1RD_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_283_09 : ~halts (TM_from_str "1RB---_0LC1RG_1LD0RD_1LE0LF_0RF1RC_0RB0RG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_283_10 : ~halts (TM_from_str "1RB---_0LC1RG_1LD0RD_1RE0LG_1LF0RA_0RG1LF_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RD0LD_1LE0RG_1RF0LA_0LG1RF_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_283_11 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1LC_0RE0RG_1LB0RF_1RD0LE_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_283_12 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1RC_1RE0LB_1RB0RF_0RE0LB_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_283_13 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1RC_1RE0LB_1RB0RF_0RE0LC_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_283_14 : ~halts (TM_from_str "1RB---_0LC1RG_1LE0RD_1LE0RG_1LF0LC_1LA1LF_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
