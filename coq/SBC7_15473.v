(* SBC7_15473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15473_00 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD1LG_0RE0LF_1LF---_0LA0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD1RG_0LE0RF_1RF---_0RA0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15473_01 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD1LG_0RE0LF_1LF1LA_0LA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD1RG_0LE0RF_1RF1RA_0RA0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15473_02 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD1LG_0RE0LF_1LF1RB_0LA0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD1RG_0LE0RF_1RF1LB_0RA0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15473_03 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD1LG_0RE1LD_1LF0LF_0LA0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD1RG_0LE1RD_1RF0RF_0RA0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15473_04 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD1LG_1RE1LA_1LF0RE_0RF0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD1RG_1LE1RA_1RF0LE_0LF0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15473_05 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD1RB_0RE0LG_1LD1LF_0LA0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD1LB_0LE0RG_1RD1RF_0RA0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15473_06 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD1RB_0RE0LG_1LF1LC_0LA0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD1LB_0LE0RG_1RF1RC_0RA0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15473_07 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD1RB_1RE0LG_1LE0LA_0RG0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD1LB_1LE0RG_1RE0RA_0LG0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15473_08 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD1RB_1RE0LG_1LE0LA_1LB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD1LB_1LE0RG_1RE0RA_1RB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15473_09 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD1RD_0RE0LF_1LF1LA_0LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD1LD_0LE0RF_1RF1RA_0RA0LG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15473_10 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0LA_1RD1RE_0RF0RB_0RG1LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15473_11 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0LA_1RD1RE_0RF0RB_1RG1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15473_12 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0LA_1RD1RE_0RF0RB_1RG1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15473_13 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0LD_0RE1RG_0RF1LF_0LA0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0RD_0LE1LG_0LF1RF_0RA0RD_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15473_14 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0LD_0RE1RG_0RF1LF_0LA1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0RD_0LE1LG_0LF1RF_0RA1LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
