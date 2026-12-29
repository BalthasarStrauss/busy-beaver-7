(* SBC7_622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=100 d1a=1 *)
Lemma sbc7_622_00 : ~halts (TM_from_str "1RB---_1LC0RA_1LE0LD_1LC0LB_1RF1LD_0LG0RF_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;0;0] [1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=100 d1a=1 *)
Lemma sbc7_622_01 : ~halts (TM_from_str "1RB---_1LC0RA_1LE0LD_1LC0LD_1RF1LB_0LG0RF_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;0;0] [1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=100 d1a=1 *)
Lemma sbc7_622_02 : ~halts (TM_from_str "1RB---_1LC0RA_1LE0LD_1LC0LD_1RF1LD_0LG0RF_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;0;0] [1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_622_03 : ~halts (TM_from_str "1RB---_1LC0RA_1LE0LD_1LC0LE_1RF1LD_1RG0RF_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_622_04 : ~halts (TM_from_str "1RB---_1LC0RA_1LG0LD_1LE0RC_1RF0LC_0LB0RC_0RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RG0RD_1RE0LC_1LF0RC_0RB0LC_0LG1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_622_05 : ~halts (TM_from_str "1RB---_1LC0RA_1LG0RD_0LC1RE_1LF0RG_0LD0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RG0LD_0RC1LE_1RF0LG_0RD0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_622_06 : ~halts (TM_from_str "1RB---_1LC0RA_1LG0RD_0LC1RE_1LF0RG_1RF0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RG0LD_0RC1LE_1RF0LG_1LF0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_622_07 : ~halts (TM_from_str "1RB---_1LC0RA_1LG0RD_0RA1RE_0RF1RD_0LC0LG_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_622_08 : ~halts (TM_from_str "1RB---_1LC0RA_1RB1LD_0RE0LE_1LF1RE_0LB1LG_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LB1RD_0LE0RE_1RF1LE_0RB1RG_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_622_09 : ~halts (TM_from_str "1RB---_1LC0RA_1RE0LD_0RB1LF_0RG0LD_0LC0LF_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LE0RD_0LB1RF_0LG0RD_0RC0RF_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_622_10 : ~halts (TM_from_str "1RB---_1LC0RA_1RE0LD_0RE1RF_1LF1RE_0RG0RD_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_622_11 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RC_0LC0LE_1RG0LD_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LC_0RC0RE_1LG0RD_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_622_12 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RC_1LC0LG_0RA0RD_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LC_1RC0RG_0LA0LD_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_622_13 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RC_1LC0LG_0RA0RD_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LC_1RC0RG_0LA0LD_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_622_14 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RC_1LC0LG_0RA0RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LC_1RC0RG_0LA0LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
