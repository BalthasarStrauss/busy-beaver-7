(* SBC7_241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_241_00 : ~halts (TM_from_str "1RB---_0LC0RE_0RE0LD_1LE1LG_1RF0LB_1LC0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LE0RD_1RE1RG_1LF0RB_1RC0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_241_01 : ~halts (TM_from_str "1RB---_0LC0RE_0RE1LD_0LC1LG_1RF0LC_1LC1RC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LE1RD_0RC1RG_1LF0RC_1RC1LC_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_241_02 : ~halts (TM_from_str "1RB---_0LC0RE_0RG0LD_1LE1LA_1RF0LB_1LC0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LG0RD_1RE1RA_1LF0RB_1RC0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_241_03 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LC_0LE0LF_1RF1RA_0RG1LB_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RD0RC_0RE0RF_1LF1LA_0LG1RB_1RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_241_04 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_0RC0LE_1RF0LC_0RG1RA_1LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_241_05 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_0RD0LE_1RF0LC_0RG1RA_1LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_241_06 : ~halts (TM_from_str "1RB---_0LC0RE_1LE0RD_0LB1RA_1RF1LB_0RG0RF_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_241_07 : ~halts (TM_from_str "1RB---_0LC0RE_1LE0RD_0LB1RA_1RF1LB_1RG0RF_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_241_08 : ~halts (TM_from_str "1RB---_0LC0RE_1LE1LD_0LE0RB_1RF0LB_0RG1RA_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RE1RD_0RE0LB_1LF0RB_0LG1LA_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_241_09 : ~halts (TM_from_str "1RB---_0LC0RE_1RD1LB_0LD1RE_0RF0LF_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_241_10 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0LD_0RB0LE_0RF1LC_1LC1RG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_241_11 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LC0RE_0RF0LA_1LD1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_241_12 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LC0RE_0RF0LF_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_241_13 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LE0LG_1RF0LA_1LD1RG_0RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_241_14 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_1RB0LE_1LF0RG_1LD0LA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1LE1RD_1LB0RE_1RF0LG_1RD0RA_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.
