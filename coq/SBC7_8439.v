(* SBC7_8439.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8439) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_8439_00 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE0LF_1LC0RC_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE0RF_1RC0LC_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8439_01 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE0LF_1LC0RC_0LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE0RF_1RC0LC_0RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_8439_02 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE0LF_1LC0RC_0RB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE0RF_1RC0LC_0LB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8439_03 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE0LF_1LF0RC_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE0RF_1RF0LC_0RA1LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8439_04 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE0LF_1LF1LG_0LA0RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE0RF_1RF1RG_0RA0LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8439_05 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE0LF_1LF1LG_0LA0RG_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE0RF_1RF1RG_0RA0LG_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8439_06 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE0RG_1LF0RC_0LA1LG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE0LG_1RF0LC_0RA1RG_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8439_07 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE1LC_1LF0RC_0RD0LG_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE1RC_1RF0LC_0LD0RG_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8439_08 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE1LF_1LC0RC_0LG0RD_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE1RF_1RC0LC_0RG0LD_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8439_09 : ~halts (TM_from_str "1RB1LE_0LC---_0LD0LB_1LE1LF_0RF0RA_1LB1RG_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RD0RB_1RE1RF_0LF0LA_1RB1LG_0LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8439_10 : ~halts (TM_from_str "1RB1LE_0LC---_0LD0LB_1LE1LF_0RF0RA_1LB1RG_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RD0RB_1RE1RF_0LF0LA_1RB1LG_0LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8439_11 : ~halts (TM_from_str "1RB1LE_0LC---_0LD0LB_1LE1LF_0RF0RA_1LB1RG_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RD0RB_1RE1RF_0LF0LA_1RB1LG_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8439_12 : ~halts (TM_from_str "1RB1LE_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG0LE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG0RE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8439_13 : ~halts (TM_from_str "1RB1LE_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG0LG_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8439_14 : ~halts (TM_from_str "1RB1LE_0LC---_0LD1RC_0LA1RE_1LF1LB_1RF0RG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RD1LC_0RA1LE_1RF1RB_1LF0LG_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
