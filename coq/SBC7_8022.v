(* SBC7_8022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8022_00 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA1RB_0RF0RG_0LA0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8022_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA1RB_0RF1LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8022_02 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA1RB_0RF1RG_0LA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8022_03 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA1RF_0LD---_0RG1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8022_04 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA1RF_0LD---_0RG1LG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8022_05 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA1RG_0RF0RD_1LA0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8022_06 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LE1RB_0RG1RF_0LA---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_8022_07 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_1LA0LA_1RC0RF_0LE0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_8022_08 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RF_1LA0LA_---1RC_1RC0RG_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_8022_09 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RF_1LA0LA_---1RC_1RC0RG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8022_10 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RG_0RE1RB_---1LF_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_8022_11 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD---_1LE0LG_0RG0LF_0LA0RD_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD---_1RE0RG_0LG0RF_0RA0LD_0RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100111 d1=100110 d1a=- *)
Lemma sbc7_8022_12 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0RG_1LE0RG_0LA1LF_1LB---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0LG_1RE0LG_0RA1RF_1RB---_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_8022_13 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0RG_1LE1RD_0LA1LF_1LB0RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0LG_1RE1LD_0RA1RF_1RB0LE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_8022_14 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0RG_1LE1RD_0LA1LF_1LB1LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0LG_1RE1LD_0RA1RF_1RB1RB_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.
