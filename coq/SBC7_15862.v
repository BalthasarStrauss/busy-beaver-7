(* SBC7_15862.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15862) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15862_00 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE0RB_0LA1LE_0RG0LE_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15862_01 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1RE0RB_0LA1LE_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15862_02 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1RE0RB_0LA1LE_0RG0LE_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15862_03 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LA_1LE1LB_1LE0LF_1LG0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RA_1RE1RB_1RE0RF_1RG0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15862_04 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LA_1LE1LB_1LE0LF_1LG0LA_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RA_1RE1RB_1RE0RF_1RG0RA_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15862_05 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LA_1LE1LB_1LE0LF_1LG0LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RA_1RE1RB_1RE0RF_1RG0RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001001 d1=001011 d1a=- *)
Lemma sbc7_15862_06 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LE_1LE1RC_1LF0RA_0LG0RC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RE_1RE1LC_1RF0LA_0RG0LC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;0;1] [1] [0;0;1;0;0;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15862_07 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RE_0LA0LG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15862_08 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RE_1LG0LA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15862_09 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RF_0LA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15862_10 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RF_0LA0RG_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15862_11 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RF_0LA0RG_0LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15862_12 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RG_0LA0LA_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15862_13 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RG_0LA0LA_0LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15862_14 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RG_0LA0LE_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
