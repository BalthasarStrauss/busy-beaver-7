(* SBC7_5176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5176_00 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD0LF_0LE1RG_1RB1LC_0RE---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD0RF_0RE1LG_1LB1RC_0LE---_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5176_01 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD0LG_0LE0RA_1RG1LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD0RG_0RE0LA_1LG1RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5176_02 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD0RD_0LE0RD_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5176_03 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD0RG_0LE0RA_1LA1LF_0LB---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD0LG_0RE0LA_1RA1RF_0RB---_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5176_04 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1LA_0LE0RA_1RG1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1RA_0RE0LA_1LG1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5176_05 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5176_06 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5176_07 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5176_08 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1LG_0LE---_1RB1LF_0LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1RG_0RE---_1LB1RF_0RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5176_09 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RB_0LE0RA_1RB1LF_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5176_10 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RB_0LE0RA_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5176_11 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RB_0LE0RE_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LB_0RE0LE_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5176_12 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RB_0LE1LG_1LA1LF_0LB---_0RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LB_0RE1RG_1RA1RF_0RB---_0LG1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5176_13 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RB_0LE1LG_1LA1LF_0LB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LB_0RE1RG_1RA1RF_0RB0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5176_14 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RB_0LE1LG_1LA1LF_0LB1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LB_0RE1RG_1RA1RF_0RB1LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
