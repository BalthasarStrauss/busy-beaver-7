(* SBC7_390.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 390) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_390_00 : ~halts (TM_from_str "1RB---_0LC0LD_0RE1LA_0LE0LC_1RF1LG_0RG0LB_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LE1RA_0RE0RC_1LF1RG_0LG0RB_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_390_01 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_0RC0LE_1RC1LB_1LG0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF1RA_0LC0RE_1LC1RB_1RG0LG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_390_02 : ~halts (TM_from_str "1RB---_0LC0LD_1RC1RD_1LE0RF_0RC0LB_1RG1RA_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_390_03 : ~halts (TM_from_str "1RB---_0LC0LD_1RD0RD_1LE0RF_0LB1RD_1RG1RA_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_390_04 : ~halts (TM_from_str "1RB---_0LC0LD_1RE1RD_1LB0LF_1RD0RF_0RA0RG_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_390_05 : ~halts (TM_from_str "1RB---_0LC0LE_0LG0LD_0RE0LA_0RF0RD_1RC1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_390_06 : ~halts (TM_from_str "1RB---_0LC0LE_0RD1RC_0LE1RE_1RF0RA_1LF0LG_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_390_07 : ~halts (TM_from_str "1RB---_0LC0LE_1LF1RD_1RE0RF_0RB0RG_1LD0LB_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_390_08 : ~halts (TM_from_str "1RB---_0LC0LE_1LF1RD_1RE0RF_0RB0RG_1LD0LB_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_390_09 : ~halts (TM_from_str "1RB---_0LC0LF_0LG0RD_1RE0LC_0RF0RA_1LC0LA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RG0LD_1LE0RC_0LF0LA_1RC0RA_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_390_10 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1RD_0LA1LF_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1LD_0RA1RF_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_390_11 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1RD_0LA1LF_1LB1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1LD_0RA1RF_1RB1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_390_12 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1RD_1LA1LF_1LB1LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1LD_1RA1RF_1RB1RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_390_13 : ~halts (TM_from_str "1RB---_0LC0LG_0LD0RB_1RE1LF_0RF0LG_1LC1RE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RD0LB_1LE1RF_0LF0RG_1RC1LE_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_390_14 : ~halts (TM_from_str "1RB---_0LC0LG_0LD0RB_1RE1LF_0RF1LG_1LC1RE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RD0LB_1LE1RF_0LF1RG_1RC1LE_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
