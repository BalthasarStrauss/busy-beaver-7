(* SBC7_051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 51) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_051_00 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1LA_1RC1LB_1LD0RD_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1RA_1LC1RB_1RD0LD_0LG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_051_01 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1LC_1RC1LB_1LD0RD_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1RC_1LC1RB_1RD0LD_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_051_02 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1RC_1RC1LB_1LD0RG_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1LC_1LC1RB_1RD0LG_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_051_03 : ~halts (TM_from_str "1RB---_0LC1LG_1LE0RD_1RC0LF_0LA1RF_1LB1RF_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RE0LD_1LC0RF_0RA1LF_1RB1LF_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_051_04 : ~halts (TM_from_str "1RB---_0LC1LG_1LF1LD_1LE1RG_0LC0LE_1LA0RB_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RF1RD_1RE1LG_0RC0RE_1RA0LB_0LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_051_05 : ~halts (TM_from_str "1RB---_0LC1LG_1RD0LB_1LE0RF_1RG0LF_0RG0RA_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_051_06 : ~halts (TM_from_str "1RB---_0LC1LG_1RD1LB_0RE0LA_1LB1RF_0RB1RD_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_051_07 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LB_1LB0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RB_1RB0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_051_08 : ~halts (TM_from_str "1RB---_0LC1RA_1RF1LD_1LE0RG_0LC0LB_0RG1RE_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LF1RD_1RE0LG_0RC0RB_0LG1LE_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_051_09 : ~halts (TM_from_str "1RB---_0LC1RB_1RE1LD_0LC0RE_0RF0LF_1LB1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_051_10 : ~halts (TM_from_str "1RB---_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_051_11 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1RG1RE_0LF0RG_1LC0LG_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_051_12 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_1LB1RE_0RD1LF_0LA0LG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1RE1RD_1RB1LE_0LD1RF_0RA0RG_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_051_13 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1RD_0LB1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_051_14 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LB_1RE1RA_0RF0LC_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.
