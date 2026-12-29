(* SBC7_6660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_6660_00 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0RD_1RA0LE_0LF0RD_1LD1LF_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LE0LD_1LA0RE_0RF0LD_1RD1RF_0LD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6660_01 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_0LC1RA_0RF1LA_1LD1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6660_02 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_0RD0LB_0LB0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6660_03 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_0RD0LB_0LC0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6660_04 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_0RD0LB_1LB0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6660_05 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_0RD0LB_1LD0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6660_06 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_1LC0LD_0LG0RF_1RD1RA_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6660_07 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_1LE1RA_1LF1LG_1LC0LE_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LE1RD_1RE1LA_1RF1RG_1RC0RE_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6660_08 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_1RE0LG_1RF0RE_1RA0RA_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6660_09 : ~halts (TM_from_str "1RB0RG_1LC---_1RF1LD_1LE1RA_1LF1LG_1LC0LE_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LF1RD_1RE1LA_1RF1RG_1RC0RE_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6660_10 : ~halts (TM_from_str "1RB0RG_1LC---_1RF1LD_1LE1RA_1LF1LG_1LC0LE_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LF1RD_1RE1LA_1RF1RG_1RC0RE_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6660_11 : ~halts (TM_from_str "1RB0RG_1LC---_1RF1RD_1LE0LD_0LC1LD_1RG1RA_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6660_12 : ~halts (TM_from_str "1RB0RG_1LC---_1RG1LD_1LE1RD_1LF0LC_0RE1RE_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6660_13 : ~halts (TM_from_str "1RB0RG_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6660_14 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LE0RD_---1RE_1RF0LF_0RB1LA_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
