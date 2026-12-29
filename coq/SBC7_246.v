(* SBC7_246.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 246) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_246_00 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LB_0RE0LG_1LB1RF_0RG0RA_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_246_01 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LB_0RE0RA_1RF0LD_0RG1RD_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_246_02 : ~halts (TM_from_str "1RB---_0LC1LB_1RF1RD_0RE0RF_1LB0LE_1RG0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_246_03 : ~halts (TM_from_str "1RB---_0LC1LC_1LD0LC_1RE0RG_0RB0RF_1RD1RA_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_246_04 : ~halts (TM_from_str "1RB---_0LC1LC_1LD0RD_0LE1RB_1RF1LG_0RC0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_1RD0LD_0RE1LB_1LF1RG_0LC0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_246_05 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1RD_0RC0LE_0LF0RA_1RB1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_246_06 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1RD_0RC0LE_0LF0RF_1RD1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_1RE1LD_0LC0RE_0RF0LF_1LD1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_246_07 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_0LC0RE_0RF0LA_1RB1RG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_246_08 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_0LC0RE_0RF0LF_1RB1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_246_09 : ~halts (TM_from_str "1RB---_0LC1LD_0LA0RD_1LE0RF_1RD0LB_1RE0RG_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_246_10 : ~halts (TM_from_str "1RB---_0LC1LD_0LC0RD_1RE1LF_0RF0RB_1LG0LA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RC0LD_1LE1RF_0LF0LB_1RG0RA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_246_11 : ~halts (TM_from_str "1RB---_0LC1LD_0LF1LA_0LE0RD_1RF1LC_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RF1RA_0RE0LD_1LF1RC_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_246_12 : ~halts (TM_from_str "1RB---_0LC1LD_0RG0LD_0LE0RF_1LF1LB_1LA1LC_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LG0RD_0RE0LF_1RF1RB_1RA1RC_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_246_13 : ~halts (TM_from_str "1RB---_0LC1LD_0RG0LD_0LE0RF_1LF1LB_1LA1RC_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LG0RD_0RE0LF_1RF1RB_1RA1LC_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_246_14 : ~halts (TM_from_str "1RB---_0LC1LD_0RG1LA_0LF0RE_0LF0LE_1RC1LB_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LG1RA_0RF0LE_0RF0RE_1LC1RB_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
