(* SBC7_055.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 55) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_055_00 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_0LE0LG_1LF1LA_1RC0RB_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_055_01 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_0LE0RE_1LF0RA_1RC0RB_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_055_02 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_0LE0RF_1LF1LA_1RC0RB_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_055_03 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_1LE0RG_0LA1LF_0LG0LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_1RE0LG_0RA1RF_0RG0RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_055_04 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_0LE---_1RB0LB_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_055_05 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_0LE0RG_1RB0LF_1RG1LD_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_055_06 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RB_0RE0RA_0LF0LF_1LG1LA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_055_07 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LE_1LE0LA_0LF0LA_1LG0RA_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0LD0RE_1RE0RA_0RF0RA_1RG0LA_0LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_055_08 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_0LE0RA_1RB0LF_0RG1LF_0LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_055_09 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_1LE0RB_0RF0RB_1LD0LA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_055_10 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LF_0RE1LA_1LF1RG_0LC0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_055_11 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_055_12 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RE_1RE0LE_1RF0RG_1LB0LG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_055_13 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RE_1RE1LC_0RF1RG_1LC1RB_0LG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_055_14 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RF_1LE0LF_1RD1LG_1RB1LD_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LF_1RE0RF_1LD1RG_1LB1RD_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
