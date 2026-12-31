(* SBC7_13815.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13815) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13815_00 : ~halts (TM_from_str "1RB0LE_0LC0LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13815_01 : ~halts (TM_from_str "1RB0LE_0LC0RA_0LD1RC_1RF1RE_1LB1RD_0RG---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13815_02 : ~halts (TM_from_str "1RB0LE_0LC0RA_0LF0RD_1RE0LC_0RC0RB_1LG---_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_0RF0LD_1LE0RC_0LC0LB_1RG---_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13815_03 : ~halts (TM_from_str "1RB0LE_0LC0RA_0LG1LD_0RE---_0RF0RE_1LB1LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_0RG1RD_0LE---_0LF0LE_1RB1RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10110 d1=10100 d1a=- *)
Lemma sbc7_13815_04 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LE1LD_1RE---_1LF0RF_0RB0LG_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_1RE1RD_1LE---_1RF0LF_0LB0RG_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [0;1;0;0] [0] [1;0;1;1;0] [1;0;1;0;0] [0;1;1;0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13815_05 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13815_06 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13815_07 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13815_08 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13815_09 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13815_10 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13815_11 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RD1LB_0RE---_1LG1RF_0RG1RG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13815_12 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RF0RD_0LE---_1LB1RC_0RE1LG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13815_13 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RF0RD_0LE0RF_1LB1RC_0RE1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13815_14 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RF0RD_0LE0RG_1LB1RC_0RE0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
