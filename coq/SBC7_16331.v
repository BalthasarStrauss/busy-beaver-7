(* SBC7_16331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16331_00 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RG_0LA---_1RF1LE_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16331_01 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RG_0LA---_1RF1LE_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16331_02 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RG_0LE---_1RF1LE_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16331_03 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RG_0LE---_1RF1LE_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16331_04 : ~halts (TM_from_str "1RB1LE_1RC1LG_0LD0RE_1RE1LA_0RF---_1LA1RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16331_05 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD1LF_---0LA_0LB1LF_0LA0RF_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD1RF_---0RA_0RB1RF_0RA0LF_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16331_06 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD1LF_0RC0LA_0LB0LD_0LA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD1RF_0LC0RA_0RB0RD_0RA0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16331_07 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD1LF_0RE0LA_0LB0LD_0LA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD1RF_0LE0RA_0RB0RD_0RA0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16331_08 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD1LF_1RC0LA_0LB0LD_0LA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD1RF_1LC0RA_0RB0RD_0RA0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16331_09 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RF_1LA1RD_---0RF_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16331_10 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RG_1LA1RD_---0RF_0LG0LC_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16331_11 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RG_1LA1RD_---0RF_1RC0LC_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_16331_12 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RF_0RG0LA_0LB0RG_1RA1RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_16331_13 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RF_0RG0LA_0LB0RG_1RE1RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_16331_14 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RF_1LF0LA_0LB0RG_1RA1RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.
