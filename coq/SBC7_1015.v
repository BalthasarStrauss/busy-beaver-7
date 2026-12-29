(* SBC7_1015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1015_00 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RC_1LE0LB_1LF0RG_1RE0LA_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LC_1RE0RB_1RF0LG_1LE0RA_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1015_01 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RC_1LE0LB_1LF0RG_1RE1LA_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LC_1RE0RB_1RF0LG_1LE1RA_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1015_02 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RC_1LE0LB_1LF0RG_1RE1LA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LC_1RE0RB_1RF0LG_1LE1RA_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1015_03 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RE_0LA0LB_1RG1RF_0RC1RC_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110101 d1=101101 d1a=10111 *)
Lemma sbc7_1015_04 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RF_1RF1LE_0LD0LC_0LB1RG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LF_1LF1RE_0RD0RC_0RB1LG_0LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1015_05 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RA_0RB0LE_1RB0LF_1LE0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LA_0LB0RE_1LB0RF_1RE0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1015_06 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RA_1RB0LE_1RB0LF_1LE0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LA_1LB0RE_1LB0RF_1RE0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1015_07 : ~halts (TM_from_str "1RB---_1RC1LD_1LD1RF_0LB1LE_0LA1LE_0RC0RG_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1015_08 : ~halts (TM_from_str "1RB---_1RC1LD_1LD1RF_0LB1LE_0LA1LE_0RC0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1015_09 : ~halts (TM_from_str "1RB---_1RC1LD_1LD1RF_0LB1LE_0LA1LE_0RC0RG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1015_10 : ~halts (TM_from_str "1RB---_1RC1LD_1LD1RF_0LB1RE_0LA1LE_0RC0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1015_11 : ~halts (TM_from_str "1RB---_1RC1LD_1LD1RF_0LB1RE_0LA1LE_0RC0RG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1015_12 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0LD_0RE0RG_1LF1RA_0LC1RC_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1015_13 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0LD_0RE0RG_1LF1RA_0LC1RF_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1015_14 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0LD_0RE1RF_1LF1RA_0LC0LG_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
