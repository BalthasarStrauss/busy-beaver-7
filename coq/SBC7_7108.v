(* SBC7_7108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7108_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7108_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7108_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7108_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LF_0RA0LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RF_0LA0RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7108_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LF_0RA0LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RF_0LA0RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7108_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1RD1LF_0RA0LB_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1LD1RF_0LA0RB_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7108_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1RD1LF_0RA0LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1LD1RF_0LA0RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7108_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1RD1LF_0RA0LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1LD1RF_0LA0RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7108_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1LE0RC_0RA0LC_1RE---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_1RE0LC_0LA0RC_1LE---_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7108_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1LE1LA_0RA0LC_1RE---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_1RE1RA_0LA0RC_1LE---_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7108_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1LE1LA_0RA0LC_1RE---_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_1RE1RA_0LA0RC_1LE---_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7108_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_0LE---_1LF0LD_0RA1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG1RD_0RE---_1RF0RD_0LA1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7108_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_0LE---_1LF0LD_0RA1LC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG1RD_0RE---_1RF0RD_0LA1RC_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7108_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_0LE---_1LF0LG_0RA1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG1RD_0RE---_1RF0RG_0LA1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7108_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_0LE---_1LF0LG_0RA1LC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG1RD_0RE---_1RF0RG_0LA1RC_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
