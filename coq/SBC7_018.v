(* SBC7_018.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_018_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LD_1RE1LG_0RB0LB_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_018_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0RD_1RE0LE_0RB0LA_0RG0RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_018_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0RD_1RF1LE_0LF1LG_0RB0LC_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD0LD_1LF1RE_0RF1RG_0LB0RC_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_018_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0RD_1RF1LE_0LF1LG_0RB0LC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD0LD_1LF1RE_0RF1RG_0LB0RC_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_018_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_1RE0LE_0RB0LE_0RG0RA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_018_05 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RB1RG_1RD0LD_0RG1RA_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_018_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD1LG_0RG1RA_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_018_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RG1RA_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_018_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD0LG_0RC1RA_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_018_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RG0LB_0LF0RD_1RD1RA_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_018_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LF0LD_1LE1LC_1RB1RE_1RG0LD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_018_11 : ~halts (TM_from_str "1RB---_1LC1RF_0RA0LD_0LE0RG_1LF0RF_1RG0LD_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_018_12 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1LE1LA_1RB0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_1RE1RA_1LB0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_018_13 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1RE0LE_0RB0LG_1RE1RA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_018_14 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1LE1LF_1RB0LG_0RG0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1RE1RF_1LB0RG_0LG0RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
