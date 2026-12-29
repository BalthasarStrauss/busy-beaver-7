(* SBC7_7321.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7321) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=011011 d1a=01 *)
Lemma sbc7_7321_00 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LG0LD_1LE---_1LF0LD_0LG0LA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RG0RD_1RE---_1RF0RD_0RG0RA_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=011011 d1a=01 *)
Lemma sbc7_7321_01 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LG0LD_1LE---_1LF0RF_0LG0LA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RG0RD_1RE---_1RF0LF_0RG0RA_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7321_02 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD1LB_1RE1LD_1RA1RF_1RE0RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7321_03 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LF1RD_0LA0RE_0RC0RB_0LD0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_1RF1LD_0RA0LE_0LC0LB_0RD0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7321_04 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LF1RD_0LA0RE_0RC0RB_0LD0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_1RF1LD_0RA0LE_0LC0LB_0RD0RF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7321_05 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RD0LC_0LE1LC_---1LF_0LG0LD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_1LD0RC_0RE1RC_---1RF_0RG0RD_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7321_06 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RD1LB_1RE1LD_1RA1RF_1RE0RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7321_07 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RE0LD_0RE1RF_1LF1RE_1RA0RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7321_08 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RF1LD_0LE0RC_1LC0LB_1RA0RF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7321_09 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RF1LD_0LE0RC_1LC0LE_1RA0RF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_7321_10 : ~halts (TM_from_str "1RB1LB_1LC1LC_0LF1RD_1LF0RE_1RF0RG_1LA1LD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RC_0RF1LD_1RF0LE_1LF0LG_1RA1RD_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7321_11 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LD0RD_1RF1LE_0LF1LG_0RB0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RD0LD_1LF1RE_0RF1RG_0LB0RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7321_12 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LE0RD_1RF0LC_0LD0LA_1RG0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RE0LD_1LF0RC_0RD0RA_1LG0RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7321_13 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LE0RD_1RG0RB_0LF---_1LG0LE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RE0LD_1LG0LB_0RF---_1RG0RE_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7321_14 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LE0RD_1RG0RB_0LF---_1LG0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RE0LD_1LG0LB_0RF---_1RG0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
