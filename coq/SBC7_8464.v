(* SBC7_8464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8464_00 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_0RB0RG_0RF---_1RD0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8464_01 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_0RB1LE_0RF---_1RG0LB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8464_02 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_0RB1RC_0RF---_1RG0LB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8464_03 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_0RB1RC_0RF---_1RG0LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8464_04 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_0RB1RD_0RF---_1RG0LB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8464_05 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_0RB1RD_0RF---_1RG0LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8464_06 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_0RB1RG_0RF---_1RD0LB_0LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8464_07 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_1LA0LF_1LF0RC_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA0LD_1RA0RF_1RF0LC_0RA1LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8464_08 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_1LA0LG_1LF0RC_0LA1RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA0LD_1RA0RG_1RF0LC_0RA1LD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_8464_09 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_1LA0RG_0RF0RB_1RD0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8464_10 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA1LD_0RE---_0RG0RF_0RB0RA_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8464_11 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA1RD_0LE0LF_1LF0RC_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA1LD_0RE0RF_1RF0LC_0RA1LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8464_12 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA1RD_0RE0LF_1LF0RC_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA1LD_0LE0RF_1RF0LC_0RA1LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8464_13 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA1RD_1LA---_0RF0RG_1RC0LB_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_8464_14 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LD1RC_1RB0LB_1RF0LF_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
