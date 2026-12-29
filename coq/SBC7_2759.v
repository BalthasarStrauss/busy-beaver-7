(* SBC7_2759.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2759) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_2759_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RD1LB_0LG1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LD1RB_0RG1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_2759_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RD1LB_1RB1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LD1RB_1LB1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_2759_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RD1LB_1RB1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LD1RB_1LB1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_2759_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RD1LB_1RC1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LD1RB_1LC1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_2759_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RD1LB_1RC1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LD1RB_1LC1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_2759_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RD1LB_1RC1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LD1RB_1LC1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_2759_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RF1LB_0LG1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LF1RB_0RG1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_2759_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1RF1LB_0LG1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1LF1RB_0RG1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2759_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_1LE---_0LB0LB_1RG0RF_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_1RE---_0RB0RB_1LG0LF_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2759_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_1LE---_0LB0LB_1RG0RF_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_1RE---_0RB0RB_1LG0LF_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2759_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_1LE---_0LB0LB_1RG0RF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_1RE---_0RB0RB_1LG0LF_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2759_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_1LE---_0LB0LB_1RG1RE_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_1RE---_0RB0RB_1LG1LE_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2759_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_1LE---_0LB0LB_1RG1RE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_1RE---_0RB0RB_1LG1LE_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2759_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_1LE---_0LB0LG_0RG0RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_1RE---_0RB0RG_0LG0LF_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2759_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_1LE---_0LB0LG_1RG0RF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_1RE---_0RB0RG_1LG0LF_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
