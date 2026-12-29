(* SBC7_3109.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3109) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3109_00 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RF1RD_1LA---_1LA1LE_1RD0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3109_01 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RF1RD_1LA---_1LA1LE_1RE0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_3109_02 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RG0RD_1LE---_0LF0RA_1LA1LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LG0LD_1RE---_0RF0LA_1RA1RF_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_3109_03 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RG0RD_1LE---_0LF0RA_1LA1LF_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LG0LD_1RE---_0RF0LA_1RA1RF_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_3109_04 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RG0RD_1LE---_0LF0RA_1LA1LF_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LG0LD_1RE---_0RF0LA_1RA1RF_0RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_3109_05 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RG0RD_1LE---_0LF0RA_1LA1LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LG0LD_1RE---_0RF0LA_1RA1RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_3109_06 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RG0RD_1LE---_0LF0RB_1LA1LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LG0LD_1RE---_0RF0LB_1RA1RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_3109_07 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RG0RD_1LE---_0LF1RG_1LA1LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LG0LD_1RE---_0RF1LG_1RA1RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3109_08 : ~halts (TM_from_str "1RB0LE_0LC0RD_---1LA_1LE1RG_1LF1RC_0RC0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_---1RA_1RE1LG_1RF1LC_0LC0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3109_09 : ~halts (TM_from_str "1RB0LE_0LC0RD_---1LA_1LE1RG_1LF1RC_1RB0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_---1RA_1RE1LG_1RF1LC_1LB0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3109_10 : ~halts (TM_from_str "1RB0LE_0LC0RD_---1LA_1LE1RG_1LF1RC_1RB0LD_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_---1RA_1RE1LG_1RF1LC_1LB0RD_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3109_11 : ~halts (TM_from_str "1RB0LE_0LC0RD_---1RD_0RE1RC_1LF0RA_0LG---_1LD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3109_12 : ~halts (TM_from_str "1RB0LE_0LC0RD_---1RD_1LA1RF_1LD1LB_1LB0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3109_13 : ~halts (TM_from_str "1RB0LE_0LC0RD_---1RD_1LA1RF_1LD1LB_1LG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3109_14 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LA0RD_1LE1RG_0LF---_1RG1LC_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RA0LD_1RE1LG_0RF---_1LG1RC_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
