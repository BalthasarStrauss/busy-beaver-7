(* SBC7_17982.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17982) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17982_00 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LA1LE_1LF1LB_0LA1LF_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RA1RE_1RF1RB_0RA1RF_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17982_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA0LF_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA0RF_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_17982_02 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA0LF_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA0RF_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17982_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA0RD_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA0LD_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17982_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LE_0RE1LA_1LF0RG_0LC0LD_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RE_0LE1RA_1RF0LG_0RC0RD_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17982_05 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LE_0RE1LA_1LF0RG_0LC1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RE_0LE1RA_1RF0LG_0RC1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17982_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LG_1LA0RC_1LF1LG_0LA0LF_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RG_1RA0LC_1RF1RG_0RA0RF_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17982_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RF_0LA1LD_1LD0RA_1LF0RG_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LF_0RA1RD_1RD0LA_1RF0LG_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_17982_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RG_0LA1LD_1LF1LB_0LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LG_0RA1RD_1RF1RB_0RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17982_09 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LC1RD_0LD0RA_1LF1LB_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1RC1LD_0RD0LA_1RF1RB_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17982_10 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD0RA_1LA0RC_1LF1LB_1RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD0LA_1RA0LC_1RF1RB_1LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17982_11 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_0LA0RF_1RF1LG_0RD---_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17982_12 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RG_1LA---_1LF1LB_0LA1LF_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD0LG_1RA---_1RF1RB_0RA1RF_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17982_13 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LB_1LD---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RB_1RD---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17982_14 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LF_1LF1LB_1LD---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RF_1RF1RB_1RD---_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
