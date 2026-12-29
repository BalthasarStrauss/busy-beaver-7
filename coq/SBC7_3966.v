(* SBC7_3966.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3966) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3966_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RD1LC_---1RE_0RG1RA_1LB1LA_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3966_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RD1LC_---1RE_0RG1RA_1LB1LA_1LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3966_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RD1LC_1RG1RE_1RD1RA_1LB1LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3966_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RD1RB_---1RE_0RF0RC_1LG0LE_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3966_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RD1RB_---1RE_0RF0RC_1LG0LE_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3966_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RD1RC_1LE1RB_1LF---_1LA1LG_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LD1LC_1RE1LB_1RF---_1RA1RG_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3966_06 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_0RA0LE_1LG0LC_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_0LA0RE_1RG0RC_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3966_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_0RA1RB_1LG0LC_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_0LA1LB_1RG0RC_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3966_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_0RB1RB_1LG0LC_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_0LB1LB_1RG0RC_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3966_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3966_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3966_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LC0LG_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RC0RG_0LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3966_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LC0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RC0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3966_13 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LC0RG_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RC0LG_0LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3966_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LC0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RC0LG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
