(* SBC7_948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_948_00 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LD_0RE0LD_1LF1RA_0LC---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_948_01 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LD_0RE1LF_1LF1RA_0LC1RC_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_948_02 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LD_0RE1LF_1LF1RA_0LC1RF_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_948_03 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LD_0RE1LG_1LF1RA_0RD1LB_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_948_04 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LD_0RE1RF_1LF1RA_0LC---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_948_05 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LD_0RE1RF_1LF1RA_0LC0RG_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_948_06 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RC_0RE1LC_1LF0RA_0LB0RC_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_948_07 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RC_0RE1LC_1LF0RA_0LB0RC_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_948_08 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RC_0RE1LC_1LF0RA_0LB0RD_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_948_09 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RC_0RE1LC_1LF0RA_0LB0RD_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_948_10 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RC_0RE1LC_1LF0RA_0LB1RD_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_948_11 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RC_0RE1LC_1LF0RA_0LB1RD_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_948_12 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RC_0RE1LF_1LF0RA_0LB0RC_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_948_13 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RF_0LE0RE_1LB1LE_1RB0RG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LF_0RE0LE_1RB1RE_1LB0LG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_948_14 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LF_0RE0LC_1LF1RA_0LC1RD_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
