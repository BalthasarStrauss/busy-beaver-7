(* SBC7_11015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11015_00 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD0LD_0RE1LB_1LF1RC_0LC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_11015_01 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD---_1LE0RE_1LF0LD_1LA0LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD---_1RE0LE_1RF0RD_1RA0RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11015_02 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD---_1LE1RD_1RF0LD_0LB0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11015_03 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD---_1LE1RD_1RF0LD_0LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11015_04 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD---_1LE1RD_1RF0LD_1LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11015_05 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD---_1LE1RD_1RF0LD_1RA0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11015_06 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD0LB_1LE0RA_1LG1LF_1LC---_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD0RB_1RE0LA_1RG1RF_1RC---_1LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11015_07 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD0LD_1LE0RA_1LG1LF_1LC---_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD0RD_1RE0LA_1RG1RF_1RC---_1LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11015_08 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD0LG_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_11015_09 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD0RB_1LE---_0LG1LF_1LE0LF_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11015_10 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD0RB_1LE---_1RB1LF_0LD0LG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11015_11 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD0RB_1LE---_1RB1LF_0LD1RB_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11015_12 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD0RB_1LE---_1RB1LF_0LD1RB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11015_13 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD0RB_1LE---_1RE1LF_0LD1RB_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11015_14 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD0RB_1LE---_1RE1LF_0LD1RB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.
