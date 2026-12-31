(* SBC7_10666.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10666) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_10666_00 : ~halts (TM_from_str "1RB1RB_0RC1RE_0LD1RG_1LA1LC_0RF---_1LC1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10666_01 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LC1RD_1RA1RB_1LF---_1RC0LG_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_10666_02 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_0LE0LC_1LA1LF_1LG0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_0RE0RC_1RA1RF_1RG0RD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_10666_03 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_0LE1LC_1LA1LF_1LG0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_0RE1RC_1RA1RF_1RG0RD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_10666_04 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_0RE---_0LG1LF_1LE0LE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_0LE---_0RG1RF_1RE0RE_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10666_05 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LB1LE_0LD0LF_1RB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RB1RE_0RD0RF_1LB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10666_06 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LB1LE_0LD0LF_1RB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RB1RE_0RD0RF_1LB0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_10666_07 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LE---_0LG1LF_1LE0LE_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RE---_0RG1RF_1RE0RE_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_10666_08 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LE---_0LG1LF_1LE0LF_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RE---_0RG1RF_1RE0RF_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_10666_09 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LE0LG_0LF1LD_1LA1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RE0RG_0RF1RD_1RA1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_10666_10 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LE0LG_0LF1LD_1LA1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RE0RG_0RF1RD_1RA1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_10666_11 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LE0LG_0LF1LD_1LA1LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RE0RG_0RF1RD_1RA1RC_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_10666_12 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LE0LG_0LF1LD_1RB1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RE0RG_0RF1RD_1LB1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_10666_13 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LE0LG_0LF1LD_1RB1LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RE0RG_0RF1RD_1LB1RC_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10666_14 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RE_1RE1LG_0RA0RF_1LG---_0LD1LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
