(* SBC7_6686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RB0LE_1LF---_1LB1RC_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LB0RE_1RF---_1RB1LC_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RB0LE_1LF---_1LB1RC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LB0RE_1RF---_1RB1LC_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RB0LE_1LF---_1LB1RC_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LB0RE_1RF---_1RB1LC_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RB0LE_1LF0RA_1LD1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LB0RE_1RF0LA_1RD1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RB0LE_1LF0RA_1LD1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LB0RE_1RF0LA_1RD1LC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RB0LE_1LF0RD_1LD1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LB0RE_1RF0LD_1RD1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RB0LE_1LF0RG_1LD1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LB0RE_1RF0LG_1RD1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RB0LE_1LF1LC_0RE1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LB0RE_1RF1RC_0LE1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RE0LE_0LF0RA_0RB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LE0RE_0RF0LA_0LB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RE0LE_0LF0RA_0RB0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LE0RE_0RF0LA_0LB0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6686_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RE0LE_1LF0RA_1LD1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LE0RE_1RF0LA_1RD1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6686_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LD_0RE1LF_0RE1RA_1LB---_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6686_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LD_0RE1LF_0RE1RA_1LB---_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6686_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LD_1LE1LA_0RD0LF_0LC1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RD_1RE1RA_0LD0RF_0RC1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6686_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LD_1LE1LA_1RB0LF_0LC1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RD_1RE1RA_1LB0RF_0RC1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
