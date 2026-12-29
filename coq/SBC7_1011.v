(* SBC7_1011.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1011) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1011_00 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0RF_0RE0LD_1LF1RA_0LG0RD_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1011_01 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0RF_0RE1RF_1LF1RA_0LG0RD_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1011_02 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0RG_0RE0LD_1LF1RA_0LC0RB_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1011_03 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1LF_0RE0RG_1LF1RA_0LC1RD_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1011_04 : ~halts (TM_from_str "1RB---_1RC1LD_0LB0LG_1LA1LE_0RF1LC_0RD1RF_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RB0RG_1RA1RE_0LF1RC_0LD1LF_0LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1011_05 : ~halts (TM_from_str "1RB---_1RC1LD_0LB0LG_1LA1LE_0RF1LC_0RD1RF_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RB0RG_1RA1RE_0LF1RC_0LD1LF_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1011_06 : ~halts (TM_from_str "1RB---_1RC1LD_0LB0RA_0LG0RE_1LC1RF_0RE0RA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RB0LA_0RG0LE_1RC1LF_0LE0LA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1011_07 : ~halts (TM_from_str "1RB---_1RC1LD_0LB0RF_0LG0RE_1LC1RF_0RE0RA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RB0LF_0RG0LE_1RC1LF_0LE0LA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1011_08 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1LE_0LG0RE_1LC1RF_0RE0RA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RB1RE_0RG0LE_1RC1LF_0LE0LA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1011_09 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RG0RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1011_10 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RG0RA_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1011_11 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RG0RA_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1011_12 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RG0RA_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1011_13 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RG0RA_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1011_14 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RG0RA_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.
