(* SBC7_12357.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12357) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12357_00 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RA0LD_1LE1LD_1LF0LG_0RE---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LA0RD_1RE1RD_1RF0RG_0LE---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12357_01 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RA0LD_1LE1LD_1LF0LG_1RE---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LA0RD_1RE1RD_1RF0RG_1LE---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12357_02 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RA0LD_1LE1LD_1LF0LG_1RE---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LA0RD_1RE1RD_1RF0RG_1LE---_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12357_03 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RA0LD_1LE1LD_1LF0LG_1RE---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LA0RD_1RE1RD_1RF0RG_1LE---_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12357_04 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RB0RD_1RA0LE_1LF1RF_1LD0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12357_05 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RB0RD_1RA0LE_1LF1RF_1LD0RB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12357_06 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RB0RD_1RA0LE_1LF1RF_1LD0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_12357_07 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_0LE0LE_1RF0LA_0RA0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_12357_08 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_0LE0RA_1RF0LA_0RA0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12357_09 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_0RE0RD_0LF0RA_1LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE0RD_0LE0LD_0RF0LA_1RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12357_10 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_0RE1RG_0LF0RA_1LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE0RD_0LE1LG_0RF0LA_1RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12357_11 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_1LB1RD_1RF0RE_0RD0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12357_12 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_1LC0LF_1RB1RA_0RA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12357_13 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_1LC0LF_1RD1RA_0RA1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12357_14 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF0LD_0LE1LF_1LC1RB_0LA0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
