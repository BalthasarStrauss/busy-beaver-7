(* SBC7_869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_869_00 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE1LE_1RB1LG_0RE0RA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_1RE1RE_1LB1RG_0LE0LA_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_869_01 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1RD_1RC1LE_0LD0LE_0RG0RA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_869_02 : ~halts (TM_from_str "1RB---_1LC1RF_0RC0LD_1LE0LE_0RB1LF_0RG0LG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LC0RD_1RE0RE_0LB1RF_0LG0RG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_869_03 : ~halts (TM_from_str "1RB---_1LC1RF_0RC0LD_1LE0RG_1RF0LG_0LD0RA_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_869_04 : ~halts (TM_from_str "1RB---_1LC1RF_0RC0LD_1LE1LE_1RB1LG_0RE0RA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LC0RD_1RE1RE_1LB1RG_0LE0LA_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_869_05 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LD_1LE1LE_1RB1LG_0RE0RA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LD0RD_1RE1RE_1LB1RG_0LE0LA_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_869_06 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LD_1RE1LG_0RB0LB_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_869_07 : ~halts (TM_from_str "1RB---_1LC1RF_0RD1LC_1RF0LE_0RF1RC_0LG0RA_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_869_08 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_0LE1LD_1RA1LD_0RB0RG_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_869_09 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1LE0RG_1RF0LG_0LD0RA_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_869_10 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1LE1LA_1RB0LG_0LF0RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_1RE1RA_1LB0RG_0RF0LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_869_11 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1LE1LA_1RB0LG_0LF0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_1RE1RA_1LB0RG_0RF0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_869_12 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1LE1LA_1RB0LG_1LF0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_1RE1RA_1LB0RG_1RF0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_869_13 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1RE0LE_0RB0LA_0RG1RE_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_869_14 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1RE0LE_0RB1LG_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
