(* SBC7_3629.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3629) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3629_00 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RC_1RF0LA_0LD1RC_0LG1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_3629_01 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RC_1RF0LA_0LD1RC_1RA1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3629_02 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RD_1RF0LE_1LG0RB_0RE0RG_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3629_03 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RD_1RF0LE_1LG0RB_0RE1RB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3629_04 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RF_0LA0LE_1LD0RB_1RG0LC_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3629_05 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RF_0LA0LE_1LD0RB_1RG0LC_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3629_06 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RF_0LA0LE_1LD0RB_1RG0LE_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_3629_07 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RF_0LA0LE_1LD0RB_1RG0LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3629_08 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_0LA0RA_1RF0LC_0RC1LE_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3629_09 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1LF_0RB0LA_0LD1RC_1RG1RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_3629_10 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1LF_0RC0LA_0LD1RC_1RG1RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3629_11 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1LF_1RE0LA_1RC0LF_1RC0RG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3629_12 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1LF_1RE1LA_1LC1RE_0LA0RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1RD1RF_1LE1RA_1RC1LE_0RA0LG_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3629_13 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RD_0RF0LE_0LG1LD_1RC0RB_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=- *)
Lemma sbc7_3629_14 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RD_1RF0LA_1LD1LA_1RG0RF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
