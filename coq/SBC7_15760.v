(* SBC7_15760.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15760) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15760_00 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LB0RD_1LE1RB_0LF---_0LA0LG_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RB0LD_1RE1LB_0RF---_0RA0RG_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15760_01 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LE_0LE---_0RA1LF_1LG0LA_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RE_0RE---_0LA1RF_1RG0RA_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15760_02 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LE_0LE---_0RA1LF_1LG0LA_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RE_0RE---_0LA1RF_1RG0RA_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15760_03 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0RF_1LE1RC_0LA0LA_0RB1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15760_04 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0RF_0LF0RG_0RC0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15760_05 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0RF_0RC1RF_0RA0LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15760_06 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0RF_0RC1RG_0LE0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15760_07 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0RF_1LE1LB_1LC0LF_0LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD0LF_1RE1RB_1RC0RF_0RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_15760_08 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD0LE_1LE1LA_0LF0RG_0LA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD0RE_1RE1RA_0RF0LG_0RA0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_15760_09 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1LC_1LE1RF_1LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1RC_1RE1LF_1RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15760_10 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RB_1LE0RG_0LF---_0LA0LE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LB_1RE0LG_0RF---_0RA0RE_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15760_11 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RB_1LE0RG_0LF---_0LA0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LB_1RE0LG_0RF---_0RA0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15760_12 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1LE_0LA0RG_0RB---_0RD1RC_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15760_13 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA0RB_0RD0LA_0LG---_1LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15760_14 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA0RB_0RD0RF_0LG---_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
