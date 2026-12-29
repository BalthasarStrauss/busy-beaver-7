(* SBC7_6819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6819_00 : ~halts (TM_from_str "1RB0RG_1LC1RG_---1RD_1LB1LE_1LG1LF_1RA0LD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_---1LD_1RB1RE_1RG1RF_1LA0RD_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6819_01 : ~halts (TM_from_str "1RB0RG_1LC1RG_---1RD_1LC1LE_1LG1LF_1RA0LD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_---1LD_1RC1RE_1RG1RF_1LA0RD_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6819_02 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LA1LD_1LE---_1RF1LF_0LC0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_0RA1RD_1RE---_1LF1RF_0RC0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6819_03 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LF0RD_1RA0RE_1RC0LC_1LE1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_6819_04 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LF1LD_0RE0RE_0RA0LB_1RA0LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6819_05 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LG0LD_1LE0LD_0LF1LG_0RB---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_0RG0RD_1RE0RD_0RF1RG_0LB---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6819_06 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LG0LD_1LE0LD_1LF1LG_0LG---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_0RG0RD_1RE0RD_1RF1RG_0RG---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6819_07 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LG0LD_1LE0LD_1LF1LG_0RA---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_0RG0RD_1RE0RD_1RF1RG_0LA---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6819_08 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LG0LD_1LE0LD_1LF1LG_0RE---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_0RG0RD_1RE0RD_1RF1RG_0LE---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6819_09 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LG0LD_1LE0LD_1LF1LG_1RB---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_0RG0RD_1RE0RD_1RF1RG_1LB---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6819_10 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LC_1RE1LG_0LC0RF_1RA---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_1RD0RC_1LE1RG_0RC0LF_1LA---_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6819_11 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LE0LD_0LC---_1RF0LA_0RA0RF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_1RE0RD_0RC---_1LF0RA_0LA0LF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6819_12 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LE1LD_1LE---_1RF1LF_0LC0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_1RE1RD_1RE---_1LF1RF_0RC0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6819_13 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LE1RD_0RA0RE_0LF---_1RG0LG_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6819_14 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RA1RD_1RB1LE_1RF0LE_0LD0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
