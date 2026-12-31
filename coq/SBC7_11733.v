(* SBC7_11733.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11733) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11733_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RC0LD_1LE1LD_0LF1LC_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LC0RD_1RE1RD_0RF1RC_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11733_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RC0LD_1LE1LD_0LF1LC_1RE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LC0RD_1RE1RD_0RF1RC_1LE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11733_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RD0LC_1LE1RG_1RA0RF_0RD0LB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11733_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_0RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11733_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_0RG1RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11733_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_0RG1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11733_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1LC1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11733_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1LG1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11733_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1RD_0RE1LD_0LC0LB_1RG1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_11733_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RG1RD_1LF1LE_1RA0RC_1LA0LD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_11733_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RG1RD_1LF1LE_1RA0RC_1LA0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11733_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RG1RD_1RF0LA_1LF---_0RD0LB_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11733_12 : ~halts (TM_from_str "1RB1RE_1LC0RB_0RE0LD_1LA---_1LD1LF_1RF0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0LE0RD_1RA---_1RD1RF_1LF0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11733_13 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LC0LD_1RA1LD_1RF0RA_0LG0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11733_14 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LC0LD_1RA1LD_1RF0RA_1LG0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
