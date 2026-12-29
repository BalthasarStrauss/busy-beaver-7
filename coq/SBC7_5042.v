(* SBC7_5042.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5042) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5042_00 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD1RG_1LE0LF_0LB0LE_0RB---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD1LG_1RE0RF_0RB0RE_0LB---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5042_01 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD1RG_1LE1LF_0LB0LE_1RG---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD1LG_1RE1RF_0RB0RE_1LG---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5042_02 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0LE_0LE1RA_1LA1RF_0RG---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5042_03 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0RF_0LE1RA_1LA0RC_0RA0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5042_04 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0RF_0LE1RA_1LA0RC_0RA1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5042_05 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0RG_0LE1RA_1LA0RF_1LB---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5042_06 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0RG_0LE1RA_1LA1RF_0RG---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5042_07 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE0LF_1LF1RC_0LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE0RF_1RF1LC_0RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5042_08 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE0RE_1LF1LB_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE0LE_1RF1RB_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5042_09 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5042_10 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE1LA_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE1RA_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5042_11 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE1LB_1LF1LC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE1RB_1RF1RC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5042_12 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE1LB_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE1RB_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5042_13 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE1LD_1LF1LB_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE1RD_1RF1RB_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5042_14 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE1RB_1LF1LB_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE1LB_1RF1RB_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
