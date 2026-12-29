(* SBC7_428.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 428) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_428_00 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1LG_1RE0RA_1LF0RA_1RB0LC_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_428_01 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1LG_1RE0RA_1LF0RF_1RB0LC_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_428_02 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1LG_1RE0RF_1LF0RA_1RB0LC_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_428_03 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1RF_0RE0RF_1LF0RA_0LG0LE_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_428_04 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1RF_0RE1RA_1LF0RA_0LG0LE_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_428_05 : ~halts (TM_from_str "1RB---_0RC0RD_0LD---_1LE1RG_1LF0LE_1RB0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD---_1RE1LG_1RF0RE_1LB0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_428_06 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0RA_1LE1RG_1LF0LE_1RB0LD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD0LA_1RE1LG_1RF0RE_1LB0RD_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_428_07 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0RA_1LE1RG_1LF0LE_1RB0LD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD0LA_1RE1LG_1RF0RE_1LB0RD_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_428_08 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0RA_1LE1RG_1LF0LE_1RB0LD_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD0LA_1RE1LG_1RF0RE_1LB0RD_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_428_09 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0RF_1LE1RG_1LF0LE_1RB0LD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD0LF_1RE1LG_1RF0RE_1LB0RD_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_428_10 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1LA_1LE1RG_1LF0LE_0RC0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD1RA_1RE1LG_1RF0RE_0LC0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_428_11 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1LA_1RE0LF_1LD0RB_1LG0RD_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD1RA_1LE0RF_1RD0LB_1RG0LD_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_428_12 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1LA_1RE0LF_1LD0RB_1LG1LE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD1RA_1LE0RF_1RD0LB_1RG1RE_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_428_13 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1LA_1RE0LF_1LF1RF_0RD1LG_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD1RA_1LE0RF_1RF1LF_0LD1RG_0RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_428_14 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1RC_1LE0RA_0LG0LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD1LC_1RE0LA_0RG0RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
