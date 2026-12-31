(* SBC7_10242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_10242_00 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RB_1LE1RA_---0LF_0LA0LB_0LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_10242_01 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RB_1LE1RA_---0LF_0LA1RD_0LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_10242_02 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RF_1LE0LC_---0LF_0LA1RB_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0LF_1RE0RC_---0RF_0RA1LB_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_10242_03 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RF_1LE0LF_---0LF_0LA1RB_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0LF_1RE0RF_---0RF_0RA1LB_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_10242_04 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RF_1LE0RC_---0LF_0LA1RB_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0LF_1RE0LC_---0RF_0RA1LB_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10242_05 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1LC_1LB0RB_1LF0LD_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1RC_1RB0LB_1RF0RD_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10242_06 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1LC_1LB0RB_1LF0LD_1LA1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1RC_1RB0LB_1RF0RD_1RA1RA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10242_07 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1LC_1LB0RB_1LF0LD_1LA1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1RC_1RB0LB_1RF0RD_1RA1RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10242_08 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1LC_1LB0RB_1LF0LD_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1RC_1RB0LB_1RF0RD_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10242_09 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1RA_1RE0LA_1RF0RG_1LD---_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10242_10 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1RF_1RE0LA_0RF---_1LC0RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_10242_11 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD0RD_1RE0LA_0RF---_1LG1RA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10242_12 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD0RE_0RE1LC_1LF1RD_0LA---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD0LE_0LE1RC_1RF1LD_0RA---_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10242_13 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD0RE_0RE1LC_1LF1RD_0LA---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD0LE_0LE1RC_1RF1LD_0RA---_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10242_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD0RE_0RE1LC_1LF1RD_0LA---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD0LE_0LE1RC_1RF1LD_0RA---_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
