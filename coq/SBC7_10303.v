(* SBC7_10303.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10303) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10303_00 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD---_0LE0LB_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10303_01 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD---_1RE0LG_1LF1RD_0LA0LB_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1LD---_1LE0RG_1RF1LD_0RA0RB_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10303_02 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD0LF_0RE0LC_0LF1RE_1LA0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1LD0RF_0LE0RC_0RF1LE_1RA0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10303_03 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD1RA_0RE0RF_1LC---_0LG0RB_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10303_04 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD1RA_0RE0RF_1LC---_0LG0RB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10303_05 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD1RA_1RE0RF_0LD---_0LG0RB_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10303_06 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD1RA_1RE0RF_0LD---_0LG0RB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10303_07 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD1RA_1RE0RF_0RF---_0LG0RB_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10303_08 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD1RA_1RE0RF_0RF---_0LG0RB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10303_09 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD1RE_0LE0RF_1RA1LF_0LD0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10303_10 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD1RE_0LE0RF_1RA1LF_0LD0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10303_11 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD0RF_0RE0LF_1LF---_0LA1LB_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD0LF_0LE0RF_1RF---_0RA1RB_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10303_12 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD0RF_0RE0LF_1LF---_0LA1RB_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD0LF_0LE0RF_1RF---_0RA1LB_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10303_13 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1LA_0RE0LF_1LF0RG_0LA---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1RA_0LE0RF_1RF0LG_0RA---_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10303_14 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RB_0RE0LF_1LF0RC_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LB_0LE0RF_1RF0LC_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
