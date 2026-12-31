(* SBC7_10736.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10736) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10736_00 : ~halts (TM_from_str "1RB1RB_1RC1LC_0RD0RD_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_0LD0LD_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10736_01 : ~halts (TM_from_str "1RB1RB_1RC1LC_0RD0RD_1LE1RB_1LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_0LD0LD_1RE1LB_1RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10736_02 : ~halts (TM_from_str "1RB1RB_1RC1LC_1LD0RA_1LE0LD_0LA0LF_---0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_1RD0LA_1RE0RD_0RA0RF_---0RG_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10736_03 : ~halts (TM_from_str "1RB1RB_1RC1LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10736_04 : ~halts (TM_from_str "1RB1RB_1RC1LC_1LD0RA_1LE0LD_0LF0LG_1LA0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_1RD0LA_1RE0RD_0RF0RG_1RA0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10736_05 : ~halts (TM_from_str "1RB1RB_1RC1LC_1LD0RA_1LE0LD_0LF0LG_1LA0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_1RD0LA_1RE0RD_0RF0RG_1RA0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10736_06 : ~halts (TM_from_str "1RB1RB_1RC1LC_1LD0RA_1LE0LD_0LF0LG_1LA1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_1RD0LA_1RE0RD_0RF0RG_1RA1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10736_07 : ~halts (TM_from_str "1RB1RB_1RC1LC_1LD0RA_1LE0LD_0LF0LG_1LA1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_1RD0LA_1RE0RD_0RF0RG_1RA1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10736_08 : ~halts (TM_from_str "1RB1RB_1RC1LC_1LD0RA_1LE0LD_0LF0LG_1LA1LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_1RD0LA_1RE0RD_0RF0RG_1RA1RF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10736_09 : ~halts (TM_from_str "1RB1RB_1RC1LC_1LD0RA_1LE0LD_0LF0LG_1RE1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_1RD0LA_1RE0RD_0RF0RG_1LE1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10736_10 : ~halts (TM_from_str "1RB1RB_1RC1LC_1LD0RA_1LF0LE_1RG0LD_0LA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RC_1RD0LA_1RF0RE_1LG0RD_0RA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10736_11 : ~halts (TM_from_str "1RB1RB_1RC1LC_1RD0RA_1RE0LF_0LD1RA_---0LG_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10736_12 : ~halts (TM_from_str "1RB1RB_1RC1LC_1RD1RE_1LE0RE_0RA0LF_---1LG_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10736_13 : ~halts (TM_from_str "1RB1RB_1RC1LC_1RD1RE_1LE0RE_0RA0LF_---1LG_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10736_14 : ~halts (TM_from_str "1RB1RB_1RC1LC_1RD1RE_1LE0RE_0RA0LF_---1LG_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
