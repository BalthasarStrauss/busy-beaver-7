(* SBC7_7289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7289_00 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LD1RG_0LE0RA_1RD0LF_1RA0LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7289_01 : ~halts (TM_from_str "1RB1LB_0RC0RD_1RD1LF_1RE0LG_1LF1RA_0RD0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7289_02 : ~halts (TM_from_str "1RB1LB_0RC0RE_0LD0LB_1LA0RA_1RF0LC_1RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7289_03 : ~halts (TM_from_str "1RB1LB_0RC0RE_0LD0LD_1LA0RA_1RF0LC_1RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7289_04 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LB0LD_1LA0RA_1RF0LC_1RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7289_05 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LB0LD_1LA0RE_1RF0LC_1RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7289_06 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD0RA_1LB1LG_0LF0LE_1LG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD0LA_1RB1RG_0RF0RE_1RG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7289_07 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD0RA_1LB1LG_0LF0LE_1RG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD0LA_1RB1RG_0RF0RE_1LG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7289_08 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD1RG_0LE0RA_1LA1LF_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD1LG_0RE0LA_1RA1RF_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_7289_09 : ~halts (TM_from_str "1RB1LB_0RC0RE_1RD1LE_0LA---_1LF1RA_1LG0LF_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LE_1LD1RE_0RA---_1RF1LA_1RG0RF_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7289_10 : ~halts (TM_from_str "1RB1LB_0RC0RF_0LD0LD_1LE0LD_1RF0LC_1RG0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7289_11 : ~halts (TM_from_str "1RB1LB_0RC0RF_0LD1RC_1LE0LD_1RF0LC_1RG0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7289_12 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD1RC_1LE0LA_1LA0LF_0RG1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_0LD1LC_1RE0RA_1RA0RF_0LG1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7289_13 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD1RC_1LE0LA_1LA0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_0LD1LC_1RE0RA_1RA0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7289_14 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LB0LD_1LE0LB_1RF0LC_1RG0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.
