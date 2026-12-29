(* SBC7_3526.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3526) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3526_00 : ~halts (TM_from_str "1RB0LE_1LC---_1LE0RD_0LF0RC_0LD1RG_1RA1LB_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1RE0LD_0RF0LC_0RD1LG_1LA1RB_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3526_01 : ~halts (TM_from_str "1RB0LE_1LC---_1LE1RD_1RA0RE_1RF1LG_1RC0RF_0LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3526_02 : ~halts (TM_from_str "1RB0LE_1LC---_1LF0RD_0LG1RE_0RC0LF_0LG1RA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1RF0LD_0RG1LE_0LC0RF_0RG1LA_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3526_03 : ~halts (TM_from_str "1RB0LE_1LC---_1LF0RD_1RF0LE_0RC1LG_1RA0RE_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3526_04 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1LD_0RA1RG_1LC0RF_1RD1LF_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3526_05 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RF0LA_0RC1RB_0LG0RE_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3526_06 : ~halts (TM_from_str "1RB0LE_1LC---_1LG1RD_0RG0LA_0LF0RE_1RD1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1RG1LD_0LG0RA_0RF0LE_1LD1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3526_07 : ~halts (TM_from_str "1RB0LE_1LC---_1LG1RD_0RG0LA_0LF1LD_1RD1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1RG1LD_0LG0RA_0RF1RD_1LD1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3526_08 : ~halts (TM_from_str "1RB0LE_1LC---_1RA1RD_0RF0LE_1RG1LF_0LE0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3526_09 : ~halts (TM_from_str "1RB0LE_1LC---_1RA1RD_0RF0LE_1RG1LF_0LE0RG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3526_10 : ~halts (TM_from_str "1RB0LE_1LC---_1RA1RD_0RF0RB_1RG1LF_0LE0RG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3526_11 : ~halts (TM_from_str "1RB0LE_1LC---_1RA1RD_0RG0LA_1RF1LG_0RC0LC_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3526_12 : ~halts (TM_from_str "1RB0LE_1LC---_1RA1RD_0RG0LA_1RF1LG_0RC1LC_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3526_13 : ~halts (TM_from_str "1RB0LE_1LC---_1RA1RD_0RG1RE_1LF0LD_1RG0LE_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3526_14 : ~halts (TM_from_str "1RB0LE_1LC---_1RC1RD_0RA0RE_1RF0RC_0LG1RD_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
