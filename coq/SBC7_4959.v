(* SBC7_4959.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4959) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4959_00 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4959_01 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4959_02 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4959_03 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4959_04 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4959_05 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4959_06 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RG_0RE1LD_1RC0LF_1LE1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4959_07 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1LA_0LE0RA_1LF0RD_0LG---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1RA_0RE0LA_1RF0LD_0RG---_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4959_08 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1LA_0LE0RA_1LF0RD_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1RA_0RE0LA_1RF0LD_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4959_09 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1LA_0LE0RA_1LF1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1RA_0RE0LA_1RF1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4959_10 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1LA_0LE0RA_1RD1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1RA_0RE0LA_1LD1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4959_11 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1LG_0LE0RA_1LF0RD_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1RG_0RE0LA_1RF0LD_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4959_12 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1LG_0LE0RA_1LF1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1RG_0RE0LA_1RF1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4959_13 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1LG_0LE0RA_1RD1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1RG_0RE0LA_1LD1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4959_14 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RB_0LE0RA_1LF0RD_0LG---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LB_0RE0LA_1RF0LD_0RG---_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
