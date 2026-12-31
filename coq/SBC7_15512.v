(* SBC7_15512.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15512) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15512_00 : ~halts (TM_from_str "1RB1LC_0RC0RA_1LD0RE_0LA1RE_0LA0LF_1LG0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LA_1RD0LE_0RA1LE_0RA0RF_1RG0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15512_01 : ~halts (TM_from_str "1RB1LC_0RC0RA_1LD1RE_0LA0LD_0RG1RF_0LF0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LA_1RD1LE_0RA0RD_0LG1LF_0RF0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15512_02 : ~halts (TM_from_str "1RB1LC_0RC0RA_1LD1RE_0LA0LE_0RG1RF_0LF0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LA_1RD1LE_0RA0RE_0LG1LF_0RF0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15512_03 : ~halts (TM_from_str "1RB1LC_0RC0RA_1LD1RE_0LA0LG_0RC1RF_0LF0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LA_1RD1LE_0RA0RG_0LC1LF_0RF0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_15512_04 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RE_1RA0LG_0LA0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [1] [0] [0;0;1] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15512_05 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD1RE_0LA1LE_1RA0LF_---1LG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15512_06 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD0RE_1RE0LG_1LF1LB_1RB0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD0LE_1LE0RG_1RF1RB_1LB0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15512_07 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD0RF_0RE0LF_1LF1LB_0LA1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD0LF_0LE0RF_1RF1RB_0RA1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15512_08 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD0RF_0RE1LD_1LF0LF_0LA0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD0LF_0LE1RD_1RF0RF_0RA0LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15512_09 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD0RF_1RE0LG_1LE0LA_1LA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD0LF_1LE0RG_1RE0RA_1RA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15512_10 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD0RG_0RE0LF_1LD1LF_0LA---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD0LG_0LE0RF_1RD1RF_0RA---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15512_11 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD0RG_0RE0LF_1LD1LF_0LA---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD0LG_0LE0RF_1RD1RF_0RA---_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15512_12 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD0RG_0RE0LF_1LD1LF_0LA---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD0LG_0LE0RF_1RD1RF_0RA---_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15512_13 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD0RG_0RE0LF_1LF---_0LA---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD0LG_0LE0RF_1RF---_0RA---_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15512_14 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD0RG_0RE0LF_1LF0LD_0LA---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD0LG_0LE0RF_1RF0RD_0RA---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
