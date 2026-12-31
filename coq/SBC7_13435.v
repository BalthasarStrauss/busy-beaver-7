(* SBC7_13435.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13435) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13435_00 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LA1RE_---0LE_0RG1LF_1RB0RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13435_01 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LA1RE_---0LE_0RG1LF_1RB0RA_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_13435_02 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RA_0LE1RA_1LF0LE_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1RD0LA_0RE1LA_1RF0RE_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D F [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13435_03 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD1RE_0LE0RA_0RG1RF_0LB---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13435_04 : ~halts (TM_from_str "1RB0LC_0RC1LD_1RD0RG_0LE0LA_1RB1LF_1LE---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1LD0LG_0RE0RA_1LB1RF_1RE---_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [0] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13435_05 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LB1LD_1LA0LG_1LC1RF_0RD0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RB1RD_1RA0RG_1RC1LF_0LD0LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_13435_06 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LB1RD_1LB0RA_0LA1LF_1RG---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13435_07 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD0RG_0RB---_1LF0LA_1RB1LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD0LG_0LB---_1RF0RA_1LB1RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13435_08 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD0RG_0RB---_1LF0LA_1RF1LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD0LG_0LB---_1RF0RA_1LF1RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13435_09 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_0LE0RA_0LF0RD_1RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13435_10 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1LB1LE_0LC0LG_1LF0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_1RB1RE_0RC0RG_1RF0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13435_11 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1LB1LE_1LF0LA_0RG0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_1RB1RE_1RF0RA_0LG0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13435_12 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1LB1LE_1LF0LA_0RG0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_1RB1RE_1RF0RA_0LG0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13435_13 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1LB1LE_1LF0LA_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_1RB1RE_1RF0RA_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13435_14 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1LB1LE_1LF0LA_1LG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_1RB1RE_1RF0RA_1RG0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
