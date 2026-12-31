(* SBC7_15705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15705_00 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LA_1LD1LB_---1RF_1LG0LA_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RA_1RD1RB_---1LF_1RG0RA_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15705_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LA_1LD1LB_---1RF_1LG0LA_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RA_1RD1RB_---1LF_1RG0RA_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15705_02 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RF_1LF0LE_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LF_1RF0RE_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15705_03 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RF_1LF0LG_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LF_1RF0RG_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15705_04 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE0RF_1LF0LG_0LA1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE0LF_1RF0RG_0RA1LB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15705_05 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE1LA_0LF0RA_0LA0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE1RA_0RF0LA_0RA0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15705_06 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE1LG_0LF0RA_0LA0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE1RG_0RF0LA_0RA0RE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15705_07 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE1LG_0LF0RG_0LA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE1RG_0RF0LG_0RA0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15705_08 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LB_1LE1LG_1LF0RG_0LA1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RB_1RE1RG_1RF0LG_0RA1LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15705_09 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LE_1LE1RB_0LF0RA_0LA1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RE_1RE1LB_0RF0LA_0RA1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G D [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15705_10 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LG_1LE0RF_1LF---_0LA1RG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RG_1RE0LF_1RF---_0RA1LG_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15705_11 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LG_1LE1LA_0LF0RA_0LA1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RG_1RE1RA_0RF0LA_0RA1RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_15705_12 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LG_1LE1LA_0LF0RA_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RG_1RE1RA_0RF0LA_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15705_13 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0RD_1LE1LA_0LF0RA_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0LD_1RE1RA_0RF0LA_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15705_14 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0RD_1LE1LG_0LF0RA_0LA0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0LD_1RE1RG_0RF0LA_0RA0RE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.
