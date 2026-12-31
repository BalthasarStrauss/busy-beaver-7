(* SBC7_12006.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12006) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12006_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RC0LD_1LE1RF_1LA0LG_0LB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LC0RD_1RE1LF_1RA0RG_0RB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12006_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RD1LB_1LC1LE_1LF---_1RB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LD1RB_1RC1RE_1RF---_1LB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12006_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RD1LB_1LC1LE_1LF---_1RB0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LD1RB_1RC1RE_1RF---_1LB0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12006_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE0RC_1LA0LG_0LD0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE0LC_1RA0RG_0RD0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12006_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE0RC_1LA0LG_0LD1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE0LC_1RA0RG_0RD1RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12006_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE1LG_1LA0LG_0RE---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE1RG_1RA0RG_0LE---_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12006_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE1LG_1LA0LG_0RE---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE1RG_1RA0RG_0LE---_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12006_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE1LG_1LA0LG_0RE---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE1RG_1RA0RG_0LE---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12006_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE1LG_1LA0LG_0RG---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE1RG_1RA0RG_0LG---_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12006_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE1LG_1LA0LG_0RG---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE1RG_1RA0RG_0LG---_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12006_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE1LG_1LA0LG_0RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE1RG_1RA0RG_0LG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_12006_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF0LD_1LE---_1RF1LB_0RB1LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LF0RD_1RE---_1LF1RB_0LB1RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12006_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF0LD_1LE1LA_1LA0LG_0LD---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LF0RD_1RE1RA_1RA0RG_0RD---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12006_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF0LD_1LE1LA_1LA1LC_0LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LF0RD_1RE1RA_1RA1RC_0RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12006_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF1LD_1LE0LD_1RB0LC_0LB1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LF1RD_1RE0RD_1LB0RC_0RB1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
