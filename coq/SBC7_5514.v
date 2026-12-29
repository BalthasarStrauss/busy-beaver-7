(* SBC7_5514.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5514) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5514_00 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LF1RD_1LE---_0RG0LB_1RG0LF_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5514_01 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5514_02 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD1RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD1LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5514_03 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5514_04 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5514_05 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE0LG_1RC1LB_1LD0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE0RG_1LC1RB_1RD0LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5514_06 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5514_07 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5514_08 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0RE1LB_1LB1RG_0LG---_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5514_09 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RG0LD_0LE1LF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LG0RD_0RE1RF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5514_10 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LA1RC_1LF1RE_0LF0RG_0LB1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5514_11 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LA1RC_1LG1RE_1LE0RF_1RA0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5514_12 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LD1RC_1RB0LE_1LF0RA_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_1RD1LC_1LB0RE_1RF0LA_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5514_13 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LD1RC_1RB0LE_1LF0RD_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_1RD1LC_1LB0RE_1RF0LD_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_5514_14 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE0RD_1LB0RG_0LF0LE_0RG1LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_1RE0LD_1RB0LG_0RF0RE_0LG1RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
