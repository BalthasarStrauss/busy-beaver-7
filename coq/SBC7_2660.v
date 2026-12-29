(* SBC7_2660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2660_00 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1LA_0LE0RF_1LG1LF_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD1RA_0RE0LF_1RG1RF_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2660_01 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RA_0LE0RF_1RB0LB_0LC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2660_02 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RA_0LE0RG_1RF0LB_0RC---_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2660_03 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RB_0LE0RF_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD1LB_0RE0LF_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2660_04 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RB_0LE0RF_1LG1LF_0LA1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD1LB_0RE0LF_1RG1RF_0RA1RB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2660_05 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RD_1RE1RF_1LE0LA_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2660_06 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RD_1RE1RF_1LF1LD_0RG0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2660_07 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2660_08 : ~halts (TM_from_str "1RB0LD_0RC1LD_1RD---_0LE0LB_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2660_09 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LC1RD_0RE0RB_1LF1RG_0LA---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2660_10 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD---_1LA0RC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2660_11 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD---_1LA0RE_1RF1LE_0RA1RG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2660_12 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD---_1LA1LA_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2660_13 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD---_1RC1LA_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2660_14 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD0RF_1LA0RG_1RC0RB_1RE0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
