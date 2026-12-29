(* SBC7_7833.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7833) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7833_00 : ~halts (TM_from_str "1RB1LC_1RC1LC_1LD0RF_0LA0LE_---1LF_1LG1RB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RC_1RD0LF_0RA0RE_---1RF_1RG1LB_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7833_01 : ~halts (TM_from_str "1RB1LC_1RC1LC_1LD0RF_1LE0LD_0LA0LG_1RB0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RC_1RD0LF_1RE0RD_0RA0RG_1LB0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7833_02 : ~halts (TM_from_str "1RB1LC_1RC1LD_0LD0LG_1RF0LE_0RD1LA_1LE1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0RD0RG_1LF0RE_0LD1RA_1RE1LE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7833_03 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD---_0LE0RG_0RF0LG_1LG0LA_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD---_0RE0LG_0LF0RG_1RG0RA_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7833_04 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD---_1LE0RE_0LB1RF_0LA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD---_1RE0LE_0RB1LF_0RA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7833_05 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0LF_1LE1LB_0LB0RG_0LE0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD0RF_1RE1RB_0RB0LG_0RE0LB_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7833_06 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0LG_1LE0RE_0LB1RF_0LA1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD0RG_1RE0LE_0RB1LF_0RA1LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7833_07 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0LG_1LE0RE_0LB1RF_0LA1RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD0RG_1RE0LE_0RB1LF_0RA1LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7833_08 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0LG_1LE0RE_0LB1RF_0LA1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD0RG_1RE0LE_0RB1LF_0RA1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7833_09 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0RC_1RE1RG_1RF1LG_0LB---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7833_10 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0RC_1RE1RG_1RF1LG_1LD---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7833_11 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0RG_1RE1RF_0LB1LF_1RA0LB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7833_12 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0RG_1RE1RF_1LA1LF_1RA0LB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7833_13 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0RG_1RE1RF_1LD1LF_1RA0LB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7833_14 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD1LF_0LE1RC_0RF0LG_1LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD1RF_0RE1LC_0LF0RG_1RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
