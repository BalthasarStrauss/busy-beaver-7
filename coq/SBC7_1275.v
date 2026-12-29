(* SBC7_1275.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1275) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1275_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0LG_0LE0RE_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0RG_0RE0LE_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1275_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RA_0LE0LD_0RA0LF_1LG---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0LA_0RE0RD_0LA0RF_1RG---_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1275_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RD_0LE0LD_0RA0LF_1LG---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0LD_0RE0RD_0LA0RF_1RG---_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RD_0LE0LG_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RD_0LE0RD_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_05 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RD_0LE0RD_1RB1LF_1LG---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0LD_0RE0LD_1LB1RF_1RG---_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_06 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RD_0LE1LB_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0LD_0RE1RB_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RD_0LE1LB_1RB1LF_1LG---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0LD_0RE1RB_1LB1RF_1RG---_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RD_0LE1RB_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0LD_0RE1LB_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RD_0LE1RB_1RC1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0LD_0RE1LB_1LC1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_10 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA---_1LF---_1RF0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_11 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA---_1LF0RG_1RE---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_12 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA0RG_1LF---_1RD---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA1RE_0LF0RG_1RC---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1275_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA1RF_1LA---_1LD0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
