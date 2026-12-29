(* SBC7_2643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2643_00 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RE_1RE1LG_0RF---_1LC1RB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2643_01 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2643_02 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RG_1LE0RA_0LA1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD0LG_1RE0LA_0RA1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2643_03 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RG_1LE0RG_0LA1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD0LG_1RE0LG_0RA1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_2643_04 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LA_1LE0RA_1LA0RF_1RC1LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1RA_1RE0LA_1RA0LF_1LC1RD_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2643_05 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LA_1LE0RA_1RF0LD_1RD0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_2643_06 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LA_1LE0RA_1RF1RC_1RD0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2643_07 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LC_1LE0RA_0RE1LF_1LA---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1RC_1RE0LA_0LE1RF_1RA---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2643_08 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LC_1LE0RA_1LA0LF_0RD---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1RC_1RE0LA_1RA0RF_0LD---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2643_09 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LC_1LE0RA_1LA1LF_1LA---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1RC_1RE0LA_1RA1RF_1RA---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2643_10 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LC_1LE0RG_0RG1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1RC_1RE0LG_0LG1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_2643_11 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LE_0LE0RA_1LA1LF_0LA---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1RE_0RE0LA_1RA1RF_0RA---_0LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_2643_12 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LE_0LE0RA_1LA1LF_0LA---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1RE_0RE0LA_1RA1RF_0RA---_1LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_2643_13 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LE_1LE0RA_1LA1LF_0LA---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1RE_1RE0LA_1RA1RF_0RA---_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_2643_14 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1LF_1LE---_1LF1LD_0LG0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1RF_1RE---_1RF1RD_0RG0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
