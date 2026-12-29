(* SBC7_5204.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5204) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5204_00 : ~halts (TM_from_str "1RB0RC_1LA0LE_---0LD_1LB0RF_0RD1RF_0RG0LA_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5204_01 : ~halts (TM_from_str "1RB0RC_1LA0LE_---0LD_1LB0RF_0RD1RF_0RG0LD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5204_02 : ~halts (TM_from_str "1RB0RC_1LA0LE_---0LD_1LB0RF_0RD1RF_0RG1LA_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5204_03 : ~halts (TM_from_str "1RB0RC_1LA0LE_---0RD_1LE0RF_0LF0LB_0LG1RA_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_---0LD_1RE0LF_0RF0RB_0RG1LA_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5204_04 : ~halts (TM_from_str "1RB0RC_1LA0LE_---0RD_1LE0RF_0LF0LB_0LG1RA_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_---0LD_1RE0LF_0RF0RB_0RG1LA_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5204_05 : ~halts (TM_from_str "1RB0RC_1LA0LE_---0RD_1LE0RF_0LF0LE_0LG1RA_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_---0LD_1RE0LF_0RF0RE_0RG1LA_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5204_06 : ~halts (TM_from_str "1RB0RC_1LA0LE_---0RD_1LE0RF_0LF0LE_0LG1RA_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_---0LD_1RE0LF_0RF0RE_0RG1LA_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5204_07 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RB0RD_0LB---_0RG1LF_1RG0LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5204_08 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RB0RD_0LB---_0RG1LF_1RG0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5204_09 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RD0LC_1LA---_0RG1LF_1RG0LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5204_10 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RD0LC_1LA---_0RG1LF_1RG0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5204_11 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RE0LD_1LB---_1RF0LC_1RG1LB_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LE0RD_1RB---_1LF0RC_1LG1RB_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5204_12 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF0LD_1LB---_0RG1RC_1RA1RE_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5204_13 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF0LD_1LB---_0RG1RC_1RG1RE_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5204_14 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF0LD_1LB0RC_0LA1RC_1RD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
