(* SBC7_14111.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14111) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14111_00 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LE0RF_0RA1LB_0LC0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RE0LF_0LA1RB_0RC0LB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14111_01 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LE0RF_0RA1LB_0LC0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RE0LF_0LA1RB_0RC0LF_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14111_02 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LE0RF_0RA1LF_0LC0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RE0LF_0LA1RF_0RC0LB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14111_03 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RE1LD_1LE1RA_0RA1LB_0LC0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1LE1RD_1RE1LA_0LA1RB_0RC0LC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14111_04 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LF0RD_1RE0LC_0RB---_1LG1RF_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0RF0LD_1LE0RC_0LB---_1RG1LF_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_14111_05 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LF0RD_1RE0LC_0RC0RB_1LG---_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0RF0LD_1LE0RC_0LC0LB_1RG---_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14111_06 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LG0RD_0RE---_0RF1RD_1LB1RG_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14111_07 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LG0RD_1RE---_1LB0RA_0RE1LC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0RG0LD_1LE---_1RB0LA_0LE1RC_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14111_08 : ~halts (TM_from_str "1RB0LF_0LC0RA_0RF1RD_1RE---_0RB0RD_1LG0LB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14111_09 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA0RD_1RE0LB_0LF0RA_1LD1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA0LD_1LE0RB_0RF0LA_1RD1RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14111_10 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB---_0LB1LF_1LG1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB---_0RB1RF_1RG1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14111_11 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB---_1RB1LF_1LG1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB---_1LB1RF_1RG1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14111_12 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB0RA_0LA1LF_1LG---_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB0LA_0RA1RF_1RG---_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14111_13 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB0RA_0LA1LF_1LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB0LA_0RA1RF_1RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14111_14 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB0RA_0LG1LF_1LG---_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB0LA_0RG1RF_1RG---_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
