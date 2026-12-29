(* SBC7_5757.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5757) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5757_00 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LA1RD_1RE0RF_1RF1LB_0RB---_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5757_01 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LD1LC_1RA0LE_1RB0RF_1RA1LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LG_1RD1RC_1LA0RE_1LB0LF_1LA1RB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5757_02 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LD1LC_1RA0LE_1RB1LF_0RB---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LG_1RD1RC_1LA0RE_1LB1RF_0LB---_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_5757_03 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LD1LC_1RA0LF_1RD0RF_0LE0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LG_1RD1RC_1LA0RF_1LD0LF_0RE0RA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_5757_04 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF0RD_0LE---_0RB0RG_0LG0LC_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_5757_05 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF0RD_0LE---_0RB1LE_0LG0LC_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_5757_06 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF0RD_0LE---_0RB1RG_0LG0LC_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5757_07 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RB1RD_1LA0LB_0RB1LF_0LD---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5757_08 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RB1RD_1LA0LD_0RB1LF_0LD---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5757_09 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD0LC_1LA0LD_0RB1LF_0LD---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5757_10 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD0RB_1LA0LB_0RB1LF_0LD---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5757_11 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD0RB_1LA0LD_0RB1LF_0LD---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5757_12 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LB_0RA1RF_1LC0RD_1RC1LA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5757_13 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LC_1RE0LA_1LB1RF_0RE0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5757_14 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LC_1RE0LA_1LB1RF_0RE0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
