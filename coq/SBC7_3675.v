(* SBC7_3675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3675_00 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD0LD_1RG1RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3675_01 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD0RG_0LC1RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3675_02 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD0RG_0LE1RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_3675_03 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD0RG_0LF1RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3675_04 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD1RF_1LA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3675_05 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD1RG_---1RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3675_06 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD1RG_0RB0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3675_07 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0RF0LA_1LD1RG_1RC0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3675_08 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3675_09 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RG_0LC0RA_1LF1RD_1LA0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LG_0RC0LA_1RF1LD_1RA0RF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3675_10 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RG_1LC0RA_1LF1RD_1LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LG_1RC0LA_1RF1LD_1RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3675_11 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1LA_1RB1LE_0LF0RD_1LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD1RA_1LB1RE_0RF0LD_1RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_3675_12 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1LB_0LD0RA_1LF1RD_0LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD1RB_0RD0LA_1RF1LD_0RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3675_13 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1LF_1LE1LA_1RB0LD_0RG1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD1RF_1RE1RA_1LB0RD_0LG1LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3675_14 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1LG_0LD0RA_1LF1RD_0RC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD1RG_0RD0LA_1RF1LD_0LC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
