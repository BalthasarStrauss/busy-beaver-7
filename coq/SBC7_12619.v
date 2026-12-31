(* SBC7_12619.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12619) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12619_00 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LD1LF_0LA---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RD1RF_0RA---_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12619_01 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_1RE0LG_1LF1LF_0LA0RE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_1LE0RG_1RF1RF_0RA0LE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12619_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LB_0LA1RF_0LC1LG_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RB_0RA1LF_0RC1RG_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12619_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG1LE_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG1RE_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_12619_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LG_1RD1LF_0LA0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RG_1LD1RF_0RA0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12619_05 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1RD_1LG0LF_0RE0LF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1LD_1RG0RF_0LE0RF_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12619_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RE_0LA0LG_0RC1LF_0LD1RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LE_0RA0RG_0LC1RF_0RD1LF_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12619_07 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RE_0LA0RA_0LF1RE_0LG1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LE_0RA0LA_0RF1LE_0RG1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_12619_08 : ~halts (TM_from_str "1RB1LC_0RC0LC_1RD0RB_1LE1RF_0LA0LE_0RG0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12619_09 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0RF_1LA1LB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0LF_1RA1RB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12619_10 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD1LE_0LA0LE_0RF---_1RG0RD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD1RE_0RA0RE_0LF---_1LG0LD_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12619_11 : ~halts (TM_from_str "1RB1LC_0RC0LE_0LD0RG_0RE1LA_1LF0LA_0LA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_0RD0LG_0LE1RA_1RF0RA_0RA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12619_12 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RE_0LA1RG_0LA1LF_0RD---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LE_0RA1LG_0RA1RF_0LD---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12619_13 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RF_0RE1LG_0LA1LE_0LA0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LF_0LE1RG_0RA1RE_0RA0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12619_14 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LE_0LA1RB_0RF0LF_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RE_0RA1LB_0LF0RF_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
