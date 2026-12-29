(* SBC7_4274.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4274) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4274_00 : ~halts (TM_from_str "1RB0LG_0LC0LG_0LA0RD_1LE1LD_0LF---_1RA1LC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RG_0RA0LD_1RE1RD_0RF---_1LA1RC_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4274_01 : ~halts (TM_from_str "1RB0LG_0LC0LG_1LD0RD_0RE0LF_1RC1LE_1LA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RG_1RD0LD_0LE0RF_1LC1RE_1RA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4274_02 : ~halts (TM_from_str "1RB0LG_0LC0LG_1LE0LD_0LE---_1RF0LG_1LA0RF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RG_1RE0RD_0RE---_1LF0RG_1RA0LF_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_4274_03 : ~halts (TM_from_str "1RB0LG_0LC0LG_1RF0LD_1LE1LA_1LC1LE_1RD1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RG_1LF0RD_1RE1RA_1RC1RE_1LD1LB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4274_04 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LD0LD_1RE1LB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4274_05 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LD0LD_1RE1LB_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4274_06 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LD0RB_1RE1LB_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4274_07 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LD1LB_1RE1LB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4274_08 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LD1LB_1RE1LB_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_4274_09 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LD1LB_1RE1RA_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4274_10 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LD1LB_1RE1RB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4274_11 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LD1LB_1RE1RB_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_4274_12 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LD1LB_1RE1RG_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4274_13 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LD1RC_1RE1LB_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4274_14 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LE0RD_1RE0LC_1LF0RB_1LD1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LA_0RE0LD_1LE0RC_1RF0LB_1RD1RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
