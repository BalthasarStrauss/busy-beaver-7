(* SBC7_4372.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4372) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_4372_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0RE_1LE0RB_1LF1LE_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0LE_1RE0LB_1RF1RE_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_4372_01 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1LD_1LE---_1LA1LB_0LB1RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD1RD_1RE---_1RA1RB_0RB1LA_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_4372_02 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1LD_1LE---_1LA1LB_1RB1RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD1RD_1RE---_1RA1RB_1LB1LA_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_4372_03 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1LD_1LE---_1LA1LB_1RB1RA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD1RD_1RE---_1RA1RB_1LB1LA_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_4372_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1LF_1LE0RB_1LF1LE_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD1RF_1RE0LB_1RF1RE_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_4372_05 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LC0RD_0RE---_0LF1LA_1LA0LD_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RC0LD_0LE---_0RF1RA_1RA0RD_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4372_06 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LC0RD_0RE---_0LF1LA_1LA0LF_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RC0LD_0LE---_0RF1RA_1RA0RF_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4372_07 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LC0RD_1RE---_1LF0RG_1LA0LF_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RC0LD_1LE---_1RF0LG_1RA0RF_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4372_08 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD---_0RE0RA_1LF1LC_1LA0LF_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD---_0LE0LA_1RF1RC_1RA0RF_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4372_09 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD0RA_1LE0RA_1LA0LF_1LA---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD0LA_1RE0LA_1RA0RF_1RA---_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4372_10 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD0RA_1LE1LB_1LA0LF_1LA---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD0LA_1RE1RB_1RA0RF_1RA---_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4372_11 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD0RB_1RE0LA_0RF---_1LC1RA_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_4372_12 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD0RD_1LE---_1LF0LC_1RG1LE_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_4372_13 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD1RC_1LE0RA_0LA0LF_1LA---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD1LC_1RE0LA_0RA0RF_1RA---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_4372_14 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD1RC_1LE0RA_0LA0LF_1LA---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD1LC_1RE0LA_0RA0RF_1RA---_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
