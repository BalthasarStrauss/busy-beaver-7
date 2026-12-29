(* SBC7_2708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2708_00 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1RA_0LE0LC_1RF1LG_0RG0LA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_0LE1LA_0RE0RC_1LF1RG_0LG0RA_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2708_01 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1RA_0RG1RE_0LF0RD_1RD0LD_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2708_02 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1RA_1RF1LE_0LD0RF_0RG0LA_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2708_03 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1RA_1RF1LE_0LD0RF_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2708_04 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1RA_1RF1LE_0LD0RF_0RG0LG_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2708_05 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1RA_1RF1LE_0LD0RF_0RG1LG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2708_06 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1RD_0RE0LC_1LF1RG_0LA0RC_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2708_07 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1RD_0RE0LC_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2708_08 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1RD_1RF1LE_0LD0RF_0RG1LG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2708_09 : ~halts (TM_from_str "1RB0LD_1LC---_0RF1RA_0RE0RE_1LF1RC_0LG0RD_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2708_10 : ~halts (TM_from_str "1RB0LD_1LC---_0RF1RA_1RG1RE_1LF1RC_0LD0RG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2708_11 : ~halts (TM_from_str "1RB0LD_1LC---_0RG1RA_1RE0LE_0RF1RB_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1001 *)
Lemma sbc7_2708_12 : ~halts (TM_from_str "1RB0LD_1LC---_1LD0LC_1RE0LF_1RA0RF_1LC1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=1 *)
Lemma sbc7_2708_13 : ~halts (TM_from_str "1RB0LD_1LC---_1LD0LD_1RE1LC_1LF0RG_1RF1RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2708_14 : ~halts (TM_from_str "1RB0LD_1LC---_1LD0RA_1LE0RF_1RA1LC_1RG1RA_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
