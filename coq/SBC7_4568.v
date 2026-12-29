(* SBC7_4568.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4568) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_4568_00 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD---_1LE1RA_1RD0LF_1LD0LE_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD---_1RE1LA_1LD0RF_1RD0RE_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_4568_01 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD1RF_1RE1LF_0LD---_0RB1RA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4568_02 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0LF_1LD1LE_0LA1LC_---0RA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0RF_1RD1RE_0RA1RC_---0LA_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4568_03 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0LF_1RE0RA_1LC1RA_1LD1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4568_04 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0LF_1RE0RA_1LC1RA_1LD1RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4568_05 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0LG_1LD1LE_0LA0LF_0RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0RG_1RD1RE_0RA0RF_0LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4568_06 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0LG_1LD1LE_0LA1LF_0LA---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0RG_1RD1RE_0RA1RF_0RA---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4568_07 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0LG_1LD1LE_0LA1LF_0LB---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0RG_1RD1RE_0RA1RF_0RB---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4568_08 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0LG_1LD1LE_0RE1LF_0LA---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0RG_1RD1RE_0LE1RF_0RA---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=001101 d1a=0011 *)
Lemma sbc7_4568_09 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0RC_0RE0RA_0LF0LD_1RG---_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=001101 d1a=0011 *)
Lemma sbc7_4568_10 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0RC_0RE0RA_1LF0LD_0LG---_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4568_11 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD1LF_1LD1LE_0LA1LC_---1RA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD1RF_1RD1RE_0RA1RC_---1LA_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4568_12 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RC_0RE---_1LF0RA_0LA0RC_1LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4568_13 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RC_0RE---_1LF0RA_0LA0RC_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4568_14 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RC_0RE---_1LF0RA_0LA1LB_1LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
