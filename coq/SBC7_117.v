(* SBC7_117.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 117) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_117_00 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RC_1RE1RG_1LB0RA_0LG0RB_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_117_01 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LA_1RE0LG_1LC1RF_0LG1LD_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD1RA_1LE0RG_1RC1LF_0RG1RD_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_117_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RB_0RB0LE_1LF0RF_1RC0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LB_0LB0RE_1RF0LF_1LC0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_117_03 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RB_0RF0LE_1LF0RF_1RC0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LB_0LF0RE_1RF0LF_1LC0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_117_04 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1RB0LE_1LB0RA_0LD1LE_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_1LB0RE_1RB0LA_0RD1RE_1LC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_117_05 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1RB0LE_1LB0RA_0LD1LE_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_1LB0RE_1RB0LA_0RD1RE_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_117_06 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1RB0LE_1LD1LC_1RD1RF_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_117_07 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LD_0RE1LG_1LF1RA_0RD0RF_0LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_117_08 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LF_0RE0RG_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_117_09 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_1LB0RE_0RC1RC_1RE1RA_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_117_10 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LE_1LE1LA_0LF0RB_1RC1LD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RE_1RE1RA_0RF0LB_1LC1RD_0RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_117_11 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LA0LE_1RB1LF_0LB1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RA0RE_1LB1RF_0RB1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_117_12 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LB0LE_1LF1LD_1LA1RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RB0RE_1RF1RD_1RA1LC_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_117_13 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_0RB0LE_1LG0RF_0LD0LA_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_0LB0RE_1RG0LF_0RD0RA_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_117_14 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0RF0LE_1LB0LF_1LE1LA_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LC_0LF0RE_1RB0RF_1RE1RA_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
