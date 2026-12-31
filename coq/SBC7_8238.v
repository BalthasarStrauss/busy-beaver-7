(* SBC7_8238.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8238) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8238_00 : ~halts (TM_from_str "1RB1LD_1LC---_0RF0RA_0LE0RC_1RC0LA_1LD1RG_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8238_01 : ~halts (TM_from_str "1RB1LD_1LC---_0RF1RA_0RE0LD_1LF1RC_0LG0RD_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8238_02 : ~halts (TM_from_str "1RB1LD_1LC---_0RF1RA_1RG1RE_1LF1RC_0LD0RG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8238_03 : ~halts (TM_from_str "1RB1LD_1LC---_0RF1RD_1LE0LA_1RF1RC_1RG1RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8238_04 : ~halts (TM_from_str "1RB1LD_1LC---_0RG0RA_1LE1RC_1RF0LF_0RD1LG_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8238_05 : ~halts (TM_from_str "1RB1LD_1LC---_0RG1RA_1RE0LE_0RF0LE_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8238_06 : ~halts (TM_from_str "1RB1LD_1LC---_0RG1RA_1RE0LE_0RF1RG_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8238_07 : ~halts (TM_from_str "1RB1LD_1LC---_1LD0RA_1LE1LA_1RF0LG_1RC1RE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1RD0LA_1RE1RA_1LF0RG_1LC1LE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8238_08 : ~halts (TM_from_str "1RB1LD_1LC---_1LE0RD_1LE0LB_1RF0LA_1RG0RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8238_09 : ~halts (TM_from_str "1RB1LD_1LC---_1LF1RA_1RE1LD_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8238_10 : ~halts (TM_from_str "1RB1LD_1LC---_1LG1RD_0RG0LE_1RF1LE_0RC1LD_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8238_11 : ~halts (TM_from_str "1RB1LD_1LC---_1RA1RD_0LG0RE_1LF0RF_0LA0RC_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1LA1LD_0RG0LE_1RF0LF_0RA0LC_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8238_12 : ~halts (TM_from_str "1RB1LD_1LC---_1RA1RD_0RG0LE_1RF1LC_0RC1RE_1LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8238_13 : ~halts (TM_from_str "1RB1LD_1LC---_1RB0LD_1RE1LC_1LF1RG_0RA1LF_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_8238_14 : ~halts (TM_from_str "1RB1LD_1LC---_1RD0RA_0LE1RF_1LF1LC_1RA1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
