(* SBC7_6928.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6928) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6928_00 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD---_0LE1LD_1RF0LB_0RA0LA_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_6928_01 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD---_1RA1RE_1RG1LF_0LD0LE_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F B A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6928_02 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0LG_1RE0RB_1LF0RA_1LC1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0RG_1LE0LB_1RF0LA_1RC1RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6928_03 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RF_---0LE_1LB1RC_1RA0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6928_04 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RF_---0LE_1LB1RC_1RA1RE_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_6928_05 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RF_1RB0LE_0LC1LF_0RD0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6928_06 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RF_1RB0LE_1LF1LC_0RA0LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6928_07 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RE_1RB0LE_1LA0LF_0LC0RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6928_08 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RF_0RA0LE_0LF0LD_1LD0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111010 d1=111111 d1a=- *)
Lemma sbc7_6928_09 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RG_0RG0LE_---0LF_1LG1LD_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6928_10 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD0RE_1LC0RA_1LF0LE_1RG1LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_6928_11 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1LF_1RE1RA_1LF0RC_1LD1LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6928_12 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LC1RD_1LE0RE_0RA0LF_0LD0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6928_13 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD---_1LB0LE_1RG1LF_0LB0LD_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6928_14 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD---_1LB0LE_1RG1LF_1LA0LD_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
