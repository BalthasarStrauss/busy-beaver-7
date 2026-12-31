(* SBC7_14674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14674_00 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0LD_1LB1RF_1LE1LD_0LB0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LE0RD_1RB1LF_1RE1RD_0RB0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14674_01 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0LD_1LE---_1LB1LF_0RA1RF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14674_02 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0LD_1LE---_1LB1LF_0RA1RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14674_03 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0LD_1LE---_1LB1LF_0RA1RF_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14674_04 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0LD_1LE---_1LB1LF_0RA1RF_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14674_05 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0LD_1LE---_1LB1LF_0RA1RF_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14674_06 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0LD_1LE---_1LB1LF_0RA1RF_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14674_07 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0LD_1LE---_1LB1RF_0RA1RF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14674_08 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0LD_1LE---_1LB1RF_0RA1RF_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14674_09 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE1LD_1RA0LB_1LF0RC_---1LB_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LE1RD_1LA0RB_1RF0LC_---1RB_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_14674_10 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0RD_1LG1LE_1LB0RA_---1RA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0LD_1RG1RE_1RB0LA_---1LA_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14674_11 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LD0RD_1RF0LE_0RB0LA_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14674_12 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LD1LA_1RF0LE_0RB0LA_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14674_13 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LF1RD_0RG0RE_1LC---_0RA1LG_0LB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14674_14 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LF1RD_0RG0RE_1LC---_0RA1LG_0LE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
