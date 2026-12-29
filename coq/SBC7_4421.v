(* SBC7_4421.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4421) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4421_00 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF0RD_0LG0RE_1LA---_1LE1RC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4421_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF0RD_0LG0RE_1LA---_1LE1RC_0LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4421_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF0RD_0LG0RE_1LA---_1LE1RC_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_4421_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF0RD_0LG0RE_1LA---_1RD1RC_0LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4421_04 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF1LD_0RD0LE_1LA---_1LE1RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0LF1RD_0LD0RE_1RA---_1RE1LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4421_05 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF1LD_0RD0LE_1LA---_1LE1RB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0LF1RD_0LD0RE_1RA---_1RE1LB_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4421_06 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF1LD_0RD0LE_1LA---_1LE1RB_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0LF1RD_0LD0RE_1RA---_1RE1LB_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4421_07 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF1LD_0RE---_1LA0LE_1LE1RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0LF1RD_0LE---_1RA0RE_1RE1LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4421_08 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF1LD_0RE---_1LA0LE_1LE1RB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0LF1RD_0LE---_1RA0RE_1RE1LB_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4421_09 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF1LD_0RE---_1LA0LE_1LE1RB_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0LF1RD_0LE---_1RA0RE_1RE1LB_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4421_10 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RG0LD_0LE---_1LF1LA_0LC0LE_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0LG0RD_0RE---_1RF1RA_0RC0RE_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4421_11 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1RD_1LF0RC_0LC0LF_1RB1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1RE1LD_1RF0LC_0RC0RF_1LB1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4421_12 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1RD_1LF0RC_0LC0LF_1RB1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1RE1LD_1RF0LC_0RC0RF_1LB1RA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4421_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RA0LD_0RE---_0LF0LC_1LA1RE_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LA0RD_0LE---_0RF0RC_1RA1LE_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4421_14 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RA0RD_0LA0LE_1RF---_1LA0LD_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LA0LD_0RA0RE_1LF---_1RA0RD_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
