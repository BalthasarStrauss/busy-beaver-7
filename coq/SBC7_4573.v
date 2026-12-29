(* SBC7_4573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_4573_00 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LB_0LA1LD_1LC0LF_0RC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RB_0RA1RD_1RC0RF_0LC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4573_01 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LE_---1LC_1LA0LF_0RC0RA_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RE_---1RC_1RA0RF_0LC0LA_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4573_02 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LE_0RC1LD_1LA0LF_---0RA_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RE_0LC1RD_1RA0RF_---0LA_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4573_03 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LE_1LA1LD_---0LF_0RD0RA_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RE_1RA1RD_---0RF_0LD0LA_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4573_04 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LE_1LA1LD_---0LF_0RD0RA_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RE_1RA1RD_---0RF_0LD0LA_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4573_05 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LE_1LA1LD_---0LF_0RG0RA_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RE_1RA1RD_---0RF_0LG0LA_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4573_06 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LE_1LA1LD_---0LF_1LA0RA_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RE_1RA1RD_---0RF_1RA0LA_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4573_07 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LE_1LA1LE_---0LF_0RG0RA_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RE_1RA1RE_---0RF_0LG0LA_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4573_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LF_0LF0LB_0LC---_0LA0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RF_0RF0RB_0RC---_0RA0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4573_09 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RG_1LA1LE_---0LF_0RG0RA_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LG_1RA1RE_---0RF_0LG0LA_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4573_10 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD1LC_1RE1RE_1LF0RB_0LD0LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4573_11 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD1LC_1RE1RE_1LF0RB_0RB0LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4573_12 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD1LC_1RE1RE_1LF0RB_0RD0LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4573_13 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD1LC_1RE1RE_1LF0RB_1RA0LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4573_14 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD---_0LE1LD_1RA0RF_0RA0RG_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
