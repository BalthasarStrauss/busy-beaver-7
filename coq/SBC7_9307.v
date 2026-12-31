(* SBC7_9307.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9307) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_9307_00 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD0RE_0LE0LA_0LF1LD_0RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD0LE_0RE0RA_0RF1RD_0LA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_9307_01 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD0RG_0LA0LF_1LA---_1RB0LC_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD0LG_0RA0RF_1RA---_1LB0RC_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9307_02 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_0LA0RF_1LB0LD_0LG1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD1LA_0RA0LF_1RB0RD_0RG1LB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9307_03 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_0LA1LF_1LB0LD_1RF0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD1LA_0RA1RF_1RB0RD_1LF0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9307_04 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_0LA1RF_1LB0LD_0LF0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD1LA_0RA1LF_1RB0RD_0RF0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9307_05 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_1RE0RG_0LA0LF_0RC---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9307_06 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_1RE0RG_0LA0RF_---0LD_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9307_07 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_1RE0RG_0LA0RF_---0LD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9307_08 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_1RE0RG_0LA0RF_---0LD_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9307_09 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_1RE0RG_0LA0RF_---0LD_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9307_10 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_1RE0RG_0LA0RF_---1LC_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9307_11 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_1RE0RG_0LA1RF_---0LA_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9307_12 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_1RE0RG_0LA1RF_---0LA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9307_13 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_1RE0RG_0LA1RF_---0LA_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9307_14 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_1RE0RG_0LA1RF_---0LD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
