(* SBC7_3886.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3886) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3886_00 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD0RC_1LE0RA_1RC1LF_0LD0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD0LC_1RE0LA_1LC1RF_0RD0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3886_01 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD1RA_1RE0RG_1LF---_1LA1LF_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0LE_1LE---_1RF1LF_1LG1RB_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0RE_1RE---_1LF1RF_1RG1LB_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_0LA1LF_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_0RA1RF_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_04 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_0LA1LF_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_0RA1RF_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_05 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_0LA1LF_1LG0LB_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_0RA1RF_1RG0RB_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_06 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_0LA1RF_1LG1LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_0RA1LF_1RG1RF_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_0LB1LF_1LG1LB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_0RB1RF_1RG1RB_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_08 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_0LB1LF_1LG1RE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_0RB1RF_1RG1LE_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_09 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_0LC1LF_1LG1LB_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_0RC1RF_1RG1RB_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_0LC1LF_1LG1LB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_0RC1RF_1RG1RB_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_0LF1LF_1LG0RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_0RF1RF_1RG0LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_0LG1LF_1LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_0RG1RF_1RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_1LC1LF_1LG1LB_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_1RC1RF_1RG1RB_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3886_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE---_1LC1LF_1LG1LB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE---_1RC1RF_1RG1RB_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
