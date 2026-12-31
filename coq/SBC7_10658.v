(* SBC7_10658.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10658) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10658_00 : ~halts (TM_from_str "1RB1RB_0RC1LB_0LD0LC_1LE0RE_0RG0LF_1LA---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RB_0RD0RC_1RE0LE_0LG0RF_1RA---_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10658_01 : ~halts (TM_from_str "1RB1RB_0RC1LB_0RD0RA_1LE1LG_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RB_0LD0LA_1RE1RG_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10658_02 : ~halts (TM_from_str "1RB1RB_0RC1LB_0RD0RA_1LE1RB_0LF---_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RB_0LD0LA_1RE1LB_0RF---_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10658_03 : ~halts (TM_from_str "1RB1RB_0RC1LB_1LA0LD_0LE---_1LF0RF_0RG0LC_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RB_1RA0RD_0RE---_1RF0LF_0LG0RC_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_10658_04 : ~halts (TM_from_str "1RB1RB_0RC1LC_0LD0RG_1RE1LA_0RF---_1LC1RA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10658_05 : ~halts (TM_from_str "1RB1RB_0RC1LC_0LD1RG_1RE1LA_0RF---_1LC1RA_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_10658_06 : ~halts (TM_from_str "1RB1RB_0RC1LC_0RD0RA_1LE1LA_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RC_0LD0LA_1RE1RA_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_10658_07 : ~halts (TM_from_str "1RB1RB_0RC1LC_0RD0RA_1LE1LA_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RC_0LD0LA_1RE1RA_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_10658_08 : ~halts (TM_from_str "1RB1RB_0RC1LC_0RD0RA_1LE1LG_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RC_0LD0LA_1RE1RG_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10658_09 : ~halts (TM_from_str "1RB1RB_0RC1LC_0RD0RA_1LE1RB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RC_0LD0LA_1RE1LB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10658_10 : ~halts (TM_from_str "1RB1RB_0RC1LC_0RD0RA_1LE1RB_0LF---_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RC_0LD0LA_1RE1LB_0RF---_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10658_11 : ~halts (TM_from_str "1RB1RB_0RC1LC_0RD0RA_1LE1RB_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RC_0LD0LA_1RE1LB_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10658_12 : ~halts (TM_from_str "1RB1RB_0RC1LC_0RD0RB_1LE1RB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RC_0LD0LB_1RE1LB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10658_13 : ~halts (TM_from_str "1RB1RB_0RC1LC_0RD0RD_1LE1RB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RC_0LD0LD_1RE1LB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10658_14 : ~halts (TM_from_str "1RB1RB_0RC1LC_1LB0RD_1LE1RB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RC_1RB0LD_1RE1LB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
