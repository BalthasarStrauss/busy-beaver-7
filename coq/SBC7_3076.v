(* SBC7_3076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3076_00 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA0RF_1LC1LG_1LE1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA0LF_1RC1RG_1RE1LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3076_01 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA0RF_1LC1RG_1LE1RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA0LF_1RC1LG_1RE1LB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3076_02 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC0LG_0LA1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC0RG_0RA1LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3076_03 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC0LG_0LA1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC0RG_0RA1LD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3076_04 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC0LG_0LA1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC0RG_0RA1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3076_05 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC0LG_0LA1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC0RG_0RA1LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3076_06 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC1LG_0LA1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC1RG_0RA1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3076_07 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC1LG_0LA1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC1RG_0RA1LD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3076_08 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC1LG_0LA1RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC1RG_0RA1LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3076_09 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC1LG_0LA1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC1RG_0RA1LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3076_10 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC1LG_0LA1RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC1RG_0RA1LD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3076_11 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1RE1RC_1LC0RA_0LG1LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3076_12 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1RE1RC_1LC0RA_1LG1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3076_13 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LA0RF_1LA0LD_1RC0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3076_14 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LA0RF_1LA0LD_1RC0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
