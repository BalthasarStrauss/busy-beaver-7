(* SBC7_309.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 309) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RF_0RG1LF_0LB1LA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LF_0LG1RF_0RB1RA_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RF_0RG1LF_0LB1LA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LF_0LG1RF_0RB1RA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RF_1RB1LF_0LB1LA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LF_1LB1RF_0RB1RA_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RF_1RB1LF_0LB1LA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LF_1LB1RF_0RB1RA_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RF_1RB1LF_0LB1LA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LF_1LB1RF_0RB1RA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RF_1RB1LF_0LB1LA_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LF_1LB1RF_0RB1RA_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RF_1RB1LF_0LB1LA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LF_1LB1RF_0RB1RA_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RF_1RB1LF_0LB1LA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LF_1LB1RF_0RB1RA_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1LG_0RG1LF_0LB1RD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1RG_0LG1RF_0RB1LD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1LG_1RB1LF_0LB1RD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1RG_1LB1RF_0RB1LD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1LG_1RB1LF_0LB1RD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1RG_1LB1RF_0RB1LD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_0RA1LF_0LB0LA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_0LA1RF_0RB0RA_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_0RA1LF_0LB0RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_0LA1RF_0RB0LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_0RA1LF_0LB1LA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_0LA1RF_0RB1RA_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_309_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_0RA1LF_0LB1LC_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_0LA1RF_0RB1RC_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
