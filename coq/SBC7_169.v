(* SBC7_169.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 169) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_169_00 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LG_1LG1RE_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RG_1RG1LE_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_169_01 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LG_0RF0LB_1LG0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RG_0LF0RB_1RG0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_169_02 : ~halts (TM_from_str "1RB---_0LC0LA_1RF0LD_1LE1LF_0RD0LB_1LC0RG_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LF0RD_1RE1RF_0LD0RB_1RC0LG_1LF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_169_03 : ~halts (TM_from_str "1RB---_0LC0LA_1RF0LD_1LE1LF_0RD0LB_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LF0RD_1RE1RF_0LD0RB_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_169_04 : ~halts (TM_from_str "1RB---_0LC0LA_1RF0LD_1LE1LF_1LC0LB_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LF0RD_1RE1RF_1RC0RB_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_169_05 : ~halts (TM_from_str "1RB---_0LC0LA_1RF1LD_0LE1LE_1LC0LB_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LF1RD_0RE1RE_1RC0RB_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_169_06 : ~halts (TM_from_str "1RB---_0LC0LA_1RG0LD_1LE1LG_1LF0LB_1RG1RC_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LG0RD_1RE1RG_1RF0RB_1LG1LC_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_169_07 : ~halts (TM_from_str "1RB---_0LC0LA_1RG0LD_1LE1LG_1LF0LB_1RG1RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LG0RD_1RE1RG_1RF0RB_1LG1LF_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_169_08 : ~halts (TM_from_str "1RB---_0LC0LB_0LF0RD_0RE0RG_1LB1RC_1RG1LG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_0RF0LD_0LE0LG_1RB1LC_1LG1RG_1RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_169_09 : ~halts (TM_from_str "1RB---_0LC0LB_0LF0RD_0RE1LG_1LC1RD_1RD1LE_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_0RF0LD_0LE1RG_1RC1LD_1LD1RE_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_169_10 : ~halts (TM_from_str "1RB---_0LC0LB_0RD1RD_1LE0RF_1RD0LB_1RG1RA_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_169_11 : ~halts (TM_from_str "1RB---_0LC0LB_0RF1RD_0RE1LA_1LF1RC_0LG0RD_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=00 d1=10 d1a=11 *)
Lemma sbc7_169_12 : ~halts (TM_from_str "1RB---_0LC0LB_1LE0LD_1RE0RA_1RF1LC_1LE0RG_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_169_13 : ~halts (TM_from_str "1RB---_0LC0LB_1LG1LD_0RE0LF_1RF0RE_1LB1RD_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1RG1RD_0LE0RF_1LF0LE_1RB1LD_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_169_14 : ~halts (TM_from_str "1RB---_0LC0LB_1LG1LD_0RE0LF_1RF0RE_1LB1RD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1RG1RD_0LE0RF_1LF0LE_1RB1LD_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
