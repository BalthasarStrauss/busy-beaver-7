(* SBC7_609.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 609) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_609_00 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_0LB1LG_1RA0LF_0LD0RC_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_0RB1RG_1LA0RF_0RD0LC_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_609_01 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_0LB1LG_1RA1RD_0LD0RC_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_0RB1RG_1LA1LD_0RD0LC_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_609_02 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_0RB0LG_0RF0RC_0LA0RG_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_609_03 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LG1RE_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RG1LE_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_609_04 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LG1RE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RG1LE_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_609_05 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LB1LF_0RG0LF_0LC0RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1RB1RF_0LG0RF_0RC0LF_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_609_06 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LC1RF_1LF0RA_0RG1RF_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_609_07 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1RE0RC_1LB0RD_1LG1LF_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1LE0LC_1RB0LD_1RG1RF_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_609_08 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1RE1LG_1RB0LF_0LD0RC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1LE1RG_1LB0RF_0RD0LC_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_609_09 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1RE1LG_1RB0RA_0RD1RF_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_609_10 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0RD_1RE0LC_1LB0RC_1LG1LF_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0LD_1LE0RC_1RB0LC_1RG1RF_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_609_11 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0RD_1RE0LD_1LB0RC_1LG1LF_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0LD_1LE0RD_1RB0LC_1RG1RF_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_609_12 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1LD_0LB0LB_0RD0RA_0RC0RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_609_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1LD_0LB0LB_0RD0RA_1RC0RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_609_14 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1LD_0LB0LB_0RG0RA_0LC0RC_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE1RD_0RB0RB_0LG0LA_0RC0LC_1RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
