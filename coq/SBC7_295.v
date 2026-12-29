(* SBC7_295.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 295) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_295_00 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_1LB0LC_1LF0RE_1LG0LA_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LE_1RB0RC_1RF0LE_1RG0RA_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_295_01 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_0LE0RB_1RB1LD_0RD0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_295_02 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_0LE0RB_1RB1LD_0RD0RG_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_295_03 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_0LE0RB_1RB1RC_0RD0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_295_04 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_0LE0RB_1RB1RC_0RD0RG_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=011010 d1a=- *)
Lemma sbc7_295_05 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_0LE1LG_1LA0LD_1RA1RG_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_295_06 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_0LE0RB_0RF1LD_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_295_07 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_0LE0RB_0RF1RC_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_295_08 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_0LE1RA_1RB1LF_0LE0RB_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_295_09 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_0RE1RA_1RB1LF_0LE0RB_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_295_10 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_1LE0RA_0LF0RB_1RB1LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LG_1RE0LA_0RF0LB_1LB1RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_295_11 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_1LE0RB_0RF0RB_0RC0LA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_295_12 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_1LE0RB_0RF0RB_1LE0LA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_295_13 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_295_14 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RA_1LE0LB_1LF0LE_0LG1RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1LD0LA_1RE0RB_1RF0RE_0RG1LE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.
