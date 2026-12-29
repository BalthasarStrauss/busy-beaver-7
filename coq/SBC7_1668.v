(* SBC7_1668.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1668) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1668_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1RD_0LE1LD_1RA1RF_0RA0RG_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1668_01 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1RD_0LE1LD_1RA1RF_0RA0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1668_02 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1RD_0LE1LD_1RE1RF_0RA0RG_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1668_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1RD_0LE1LD_1RE1RF_0RA0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1668_04 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1RD_0LE1LD_1RE1RF_0RA0RG_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_1668_05 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1RD_1RE1LE_1RB0LF_0RG1LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1668_06 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_0RE1LG_1RE1LA_0RB---_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_0LE1RG_1LE1RA_0LB---_1LD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_1668_07 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_0LF---_0RG0RA_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_0RF---_0LG0LA_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_1668_08 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_0LF---_0RG0RE_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_0RF---_0LG0LE_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_1668_09 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_0LF---_0RG0RE_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_0RF---_0LG0LE_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_1668_10 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_0LF---_0RG0RF_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_0RF---_0LG0LF_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_1668_11 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_0LF---_0RG0RG_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_0RF---_0LG0LG_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_1668_12 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_0LF1LG_1RE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_0RF1RG_1LE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_1668_13 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_1RB1LG_0RE0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_1LB1RG_0LE0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1668_14 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0RA_1RE0LE_0RB0LA_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
