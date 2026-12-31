(* SBC7_14367.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14367) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14367_00 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD0RF_0LE0LE_1RA1LC_0LA1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD0LF_0RE0RE_1LA1RC_0RA1RF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14367_01 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD1LE_1LE---_0LF0LF_1LA0RA_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD1RE_1RE---_0RF0RF_1RA0LA_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14367_02 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD1LE_1LE---_1RC0LF_1LA0RA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD1RE_1RE---_1LC0RF_1RA0LA_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_14367_03 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD1LE_1LE---_1RC0LF_1LA0RA_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD1RE_1RE---_1LC0RF_1RA0LA_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_14367_04 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD---_1LE0RF_1RA1LF_1LA0RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F D [0] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14367_05 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD1LF_1LB0LA_---0RF_1LG0RG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD1RF_1RB0RA_---0LF_1RG0LG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_14367_06 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD---_1LD1LE_0LF0RE_1RG0LA_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [0] [0] [1;1;0] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14367_07 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD1RD_1LE---_0LA1RB_0RB0RD_1LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [0] [0;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14367_08 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1LF_1LD0LA_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14367_09 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1LF_1LD0LA_0RB1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14367_10 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1LF_1LD0LA_0RB1RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14367_11 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1RF_1LD0LA_0RB0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14367_12 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1RF_1LD0LA_0RB1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14367_13 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1RF_1LD0LA_0RB1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14367_14 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LB1RD_0RE0RB_1LF1RA_0LA---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.
