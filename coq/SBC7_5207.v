(* SBC7_5207.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5207) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5207_00 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RD1RC_1LD1LE_1LA0LG_---1RC_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0LD1LC_1RD1RE_1RA0RG_---1LC_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5207_01 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RG0LD_1LE---_1LA0RC_0RE1RC_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5207_02 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RG0LD_1LE---_1LA0RC_0RE1RC_1LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_5207_03 : ~halts (TM_from_str "1RB0RC_1LA0LF_1LF1RD_1RE0RC_1LE1LB_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_1RF1LD_1LE0LC_1RE1RB_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5207_04 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RA1RD_0RE0LA_0RB---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5207_05 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RA1RD_0RE0LA_1LA---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5207_06 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RA1RD_0RE0LA_1LF---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5207_07 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RB1LD_0LE0LE_1LB1LG_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_1LB1RD_0RE0RE_1RB1RG_0RD1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5207_08 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RB1LD_0LE0RF_1LB1LG_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_1LB1RD_0RE0LF_1RB1RG_0RD1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5207_09 : ~halts (TM_from_str "1RB0RC_1LA0LG_---0RD_1RE0LE_0LF0RG_1LD1RF_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5207_10 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LB1RD_0RE0RG_1RF---_1LB0LC_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0RB1LD_0LE0LG_1LF---_1RB0RC_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5207_11 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LF1LD_0LE---_1LF1LC_1RA0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0RF1RD_0RE---_1RF1RC_1LA0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5207_12 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LF1LD_0LE---_1RF1LC_1RB0LG_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0RF1RD_0RE---_1LF1RC_1LB0RG_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5207_13 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LF1LD_0LE0RB_1LF1LC_1RA0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0RF1RD_0RE0LB_1RF1RC_1LA0RD_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5207_14 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RD1RC_1LE1LB_1LF---_1RB1LB_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0LD1LC_1RE1RB_1RF---_1LB1RB_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
