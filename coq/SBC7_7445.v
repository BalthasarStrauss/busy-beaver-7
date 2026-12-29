(* SBC7_7445.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7445) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_7445_00 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LD0LC_1LA1LG_1RF1LA_1RD0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RD0RC_1RA1RG_1LF1RA_1LD0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_7445_01 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LD0LC_1LA1LG_1RF1LA_1RD1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RD0RC_1RA1RG_1LF1RA_1LD1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_7445_02 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LD0LC_1LA1LG_1RF1LE_1RD0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RD0RC_1RA1RG_1LF1RE_1LD0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7445_03 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LE1RD_0RC1LB_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RE1LD_0LC1RB_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7445_04 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LE1RD_0RC1LF_0LA0RG_0LE0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RE1LD_0LC1RF_0RA0LG_0RE0LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7445_05 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF0RD_1LA0RD_0RC0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF0LD_1RA0LD_0LC0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7445_06 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF0RD_1LA0RD_0RC0RD_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF0LD_1RA0LD_0LC0LD_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7445_07 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF0RD_1LA0RD_0RC1LE_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF0LD_1RA0LD_0LC1RE_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7445_08 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF0RD_1LA0RD_0RC1RA_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF0LD_1RA0LD_0LC1LA_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7445_09 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF0RD_1LA0RD_1LB0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF0LD_1RA0LD_1RB0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7445_10 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF0RD_1LA0RG_0RC0LB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF0LD_1RA0LG_0LC0RB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7445_11 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF0RD_1LA0RG_0RC0LF_0LG---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF0LD_1RA0LG_0LC0RF_0RG---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_7445_12 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF0RD_1LA0RG_0RC0LF_0LG---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF0LD_1RA0LG_0LC0RF_0RG---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_7445_13 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF0RD_1LA0RG_0RC0LF_0LG---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF0LD_1RA0LG_0LC0RF_0RG---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7445_14 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF0RD_1LA0RG_0RC0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF0LD_1RA0LG_0LC0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
