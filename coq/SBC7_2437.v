(* SBC7_2437.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2437) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2437_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RC_0LF1LE_0RA0LD_0LG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LC_0RF1RE_0LA0RD_0RG0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2437_01 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RC_0LF1LE_0RA0LD_0LG0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LC_0RF1RE_0LA0RD_0RG0LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2437_02 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RC_0LF1LE_0RA0LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LC_0RF1RE_0LA0RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2437_03 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RC_0LF1LE_0RA0LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LC_0RF1RE_0LA0RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2437_04 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RC_0LF1LE_0RA0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LC_0RF1RE_0LA0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2437_05 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RC_0LF1LE_0RA0LD_1LG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LC_0RF1RE_0LA0RD_1RG0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2437_06 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RC_0LF1LE_0RA0LD_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LC_0RF1RE_0LA0RD_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2437_07 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RC_0LF1LE_0RA0LD_1LG0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LC_0RF1RE_0LA0RD_1RG0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2437_08 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RC_0LF1LE_0RA0LD_1LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LC_0RF1RE_0LA0RD_1RG0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_2437_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD0LD_1LA1RD_0RF---_1RG0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_2437_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD0LD_1LA1RD_0RF---_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2437_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD0LD_1LA1RD_1RF---_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_2437_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD1LD_1RD1LA_1RA1RF_0RE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_2437_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD1LD_1RD1LA_1RA1RF_0RE0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2437_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD1RE_0LA1LD_0RG0RF_0RB0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
