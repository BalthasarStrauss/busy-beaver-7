(* SBC7_4247.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4247) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_4247_00 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LD1RD_0RG1RE_1LB---_0LG1LA_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4247_01 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0LA_1LE0RE_0LB1RC_0LG---_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0RA_1RE0LE_0RB1LC_0RG---_0LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4247_02 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0LA_1LE0RE_0LB1RC_0LG---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0RA_1RE0LE_0RB1LC_0RG---_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4247_03 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0LA_1LE0RE_0LB1RC_0LG---_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0RA_1RE0LE_0RB1LC_0RG---_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4247_04 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0LF_1LE1RB_0LB0RA_1LE0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4247_05 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0LG_1LE1RB_0LB0RA_1LE---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4247_06 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0RB_1RE0RA_0LA0LF_1LE1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_4247_07 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0RB_1RE1RA_0LA---_1LA0LG_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4247_08 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1LG_1LE1RB_0LB0RA_1LE---_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4247_09 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1LG_1LE1RB_0LB0RA_1LE0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4247_10 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RA_1LE---_0LA1RC_0RG0RD_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4247_11 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RA_1LE---_0LA1RE_0RG0RD_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_4247_12 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RB_1LE0RE_0RB---_1LB0LG_0LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_4247_13 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RB_1LE0RE_0RB---_1LB0LG_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4247_14 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RG_1LE0RB_0LA1RF_1LE0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
