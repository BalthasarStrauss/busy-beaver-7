(* SBC7_6355.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6355) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6355_00 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1LC_1RE1LE_0LG0RA_---1LD_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1RC_1LE1RE_0RG0LA_---1RD_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6355_01 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LE1LD_0RB0LG_1RA0LF_1RG0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RE1RD_0LB0RG_1LA0RF_1LG0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6355_02 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LE1RD_0RG0RC_0LF0RB_1RF1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6355_03 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LE1RD_0RG0RC_1RB0LF_1RF1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_6355_04 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE0LG_1LB0LA_1RA1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE0RG_1RB0RA_1LA1LE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6355_05 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE0RC_1LB0LD_0RG1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE0LC_1RB0RD_0LG1LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6355_06 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE0RC_1LB0LD_0RG1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE0LC_1RB0RD_0LG1LE_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6355_07 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE0RC_1LB0LG_0RA1RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE0LC_1RB0RG_0LA1LE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6355_08 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE0RC_1LB1LG_0RA1RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE0LC_1RB1RG_0LA1LE_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6355_09 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE1LE_1LB0LG_0RA1RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE1RE_1RB0RG_0LA1LE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6355_10 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE1LE_1LB0LG_1RA1RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE1RE_1RB0RG_1LA1LE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6355_11 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE1LE_1LB0LG_1RA1RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE1RE_1RB0RG_1LA1LE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_6355_12 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE1LG_1LB0LA_1RA1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE1RG_1RB0RA_1LA1LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_6355_13 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE1LG_1LB0LA_1RA1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE1RG_1RB0RA_1LA1LE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6355_14 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE1RA_1LB0LG_0RA1RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE1LA_1RB0RG_0LA1LE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
