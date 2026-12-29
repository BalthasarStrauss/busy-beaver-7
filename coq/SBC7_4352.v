(* SBC7_4352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4352_00 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD---_1LE0RG_0RA1LF_0LD0LB_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD---_1RE0LG_0LA1RF_0RD0RB_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4352_01 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD---_1LE0RG_0RA1LF_0LD0RF_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD---_1RE0LG_0LA1RF_0RD0LF_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4352_02 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD---_1LE0RG_0RA1LF_0LD1RD_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD---_1RE0LG_0LA1RF_0RD1LD_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4352_03 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD---_1LE1RE_0LA1RF_1LB0LA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD---_1RE1LE_0RA1LF_1RB0RA_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4352_04 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD---_1LE1RE_0LA1RF_1LB0LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD---_1RE1LE_0RA1LF_1RB0RD_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4352_05 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0LF_1LE0RA_0RF1LF_0LD0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD0RF_1RE0LA_0LF1RF_0RD0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4352_06 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0LF_1LE0RA_0RF1LF_0LD0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD0RF_1RE0LA_0LF1RF_0RD0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4352_07 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0LG_1LE0RA_0RF1LF_0LD0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD0RG_1RE0LA_0LF1RF_0RD0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4352_08 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0RA_1LB0RC_1LF---_0LA0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD0LA_1RB0LC_1RF---_0RA0RF_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4352_09 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0RA_1LB0RC_1LF---_0LA0LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD0LA_1RB0LC_1RF---_0RA0RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4352_10 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0RB_1LE1RA_---0LF_0LA0RA_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4352_11 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0RG_1LB1RG_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4352_12 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0RG_1LE0RE_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4352_13 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0RG_1LE1RG_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4352_14 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LC_1LB0RB_1LF---_0LG1RA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RC_1RB0LB_1RF---_0RG1LA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
