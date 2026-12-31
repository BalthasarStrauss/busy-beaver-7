(* SBC7_8275.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8275) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_8275_00 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LA0LB_1LC1RF_0RE0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8275_01 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RA0LB_1LA---_0RF0RA_0RG0LB_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8275_02 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RA0LB_1LA---_0RF0RA_0RG0LB_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8275_03 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RA0LB_1LA---_0RF0RA_0RG0LG_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8275_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RA0RA_0LE0RF_1RF0LA_0RB1LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8275_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RE0RA_0LE0RF_1RF0LA_0RB1LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_8275_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_0RA0RA_1RG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_0LA0LA_1LG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_8275_07 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_0RA1RD_1RG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_0LA1LD_1LG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_8275_08 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_0RA1RE_1LD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_0LA1LE_1RD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_8275_09 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_0RA1RE_1RG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_0LA1LE_1LG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8275_10 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0LC0LF_1LB0RA_1LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_0RC0RF_1RB0LA_1RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8275_11 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RD_0LC1RE_0RD1RF_0RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8275_12 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA1RC_0LE0LA_0LF---_1LA0RG_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA1LC_0RE0RA_0RF---_1RA0LG_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8275_13 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA1RC_0RB0LA_1LF0RD_1RE1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA1LC_0LB0RA_1RF0LD_1LE1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8275_14 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA1RC_1LE0LA_0LF---_1LA0RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA1LC_1RE0RA_0RF---_1RA0LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
