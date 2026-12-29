(* SBC7_7877.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7877) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7877_00 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LF_1LE0RG_0LF1LB_0LA0LE_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RF_1RE0LG_0RF1RB_0RA0RE_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_7877_01 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LF_1RE0RG_0LA1LF_0LE1LF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RF_1LE0LG_0RA1RF_0RE1RF_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7877_02 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RF_0LF---_0LA0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LF_0RF---_0RA0LF_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7877_03 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RF_0LF---_0LA1LC_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LF_0RF---_0RA1RC_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7877_04 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RF_0LF---_0LA1RB_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LF_0RF---_0RA1LB_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7877_05 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RF_0LF0LE_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LF_0RF0RE_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7877_06 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RF_0LF0LE_0LA1RB_1LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LF_0RF0RE_0RA1LB_1RG1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7877_07 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RF_0LF0LE_0LA1RB_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LF_0RF0RE_0RA1LB_1LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7877_08 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RF_0LF1RC_0LA1RB_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LF_0RF1LC_0RA1LB_1RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7877_09 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RG_0LF1LB_0LA0LE_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LG_0RF1RB_0RA0RE_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7877_10 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RG_0LF1LB_0LA0LE_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LG_0RF1RB_0RA0RE_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7877_11 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RG_0LF1LB_0LA0LE_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LG_0RF1RB_0RA0RE_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7877_12 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE1RC_0LF0LA_1RC1LD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE1LC_0RF0RA_1LC1RD_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7877_13 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE1RG_0LF---_0LA0LE_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE1LG_0RF---_0RA0RE_0LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7877_14 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE1RG_0LF---_0LA0LE_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE1LG_0RF---_0RA0RE_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
