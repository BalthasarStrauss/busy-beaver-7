(* SBC7_11767.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11767) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11767_00 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LA0LD_0LE1LE_1RA0RF_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11767_01 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LA0LD_0LE1LE_1RA0RF_1RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11767_02 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_0RB0LF_---0RF_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_0LB0RF_---0LF_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_03 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LA_0LF0RA_1LA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RA_0RF0LA_1RA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_04 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LA_0LF0RA_1LG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RA_0RF0LA_1RG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_05 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LA_0LF0RA_1LG1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RA_0RF0LA_1RG1RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_06 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LA_0LF0RA_1LG1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RA_0RF0LA_1RG1RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_07 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LA_0LF0RA_1LG1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RA_0RF0LA_1RG1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_08 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LA_0LF0RA_1LG1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RA_0RF0LA_1RG1RD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_09 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LA_1LF0RA_1LG0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RA_1RF0LA_1RG0LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_10 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LA_1LF0RA_1LG0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RA_1RF0LA_1RG0LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_11 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LA_1LF0RA_1LG0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RA_1RF0LA_1RG0LC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_12 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LG_0LF0RA_1LG1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RG_0RF0LA_1RG1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11767_13 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LG_1LF0RA_1LG0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RG_1RF0LA_1RG0LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11767_14 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1RB0LF_---0RF_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1LB0RF_---0LF_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
