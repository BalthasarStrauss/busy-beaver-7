(* SBC7_15840.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15840) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15840_00 : ~halts (TM_from_str "1RB1LE_0LC0LE_---1RD_0RE1LB_1LF0RG_0LA0LD_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RE_---1LD_0LE1RB_1RF0LG_0RA0RD_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15840_01 : ~halts (TM_from_str "1RB1LE_0LC0LE_0LA1RD_0RE1LB_1LF0RC_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RE_0RA1LD_0LE1RB_1RF0LC_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15840_02 : ~halts (TM_from_str "1RB1LE_0LC0LE_0LA1RD_0RE1LB_1LF0RC_0LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RE_0RA1LD_0LE1RB_1RF0LC_0RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15840_03 : ~halts (TM_from_str "1RB1LE_0LC0LE_0LG1RD_0RE1LB_1LF0RC_0LA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RE_0RG1LD_0LE1RB_1RF0LC_0RA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15840_04 : ~halts (TM_from_str "1RB1LE_0LC0LE_0LG1RD_0RE1LB_1LF0RC_0LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RE_0RG1LD_0LE1RB_1RF0LC_0RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15840_05 : ~halts (TM_from_str "1RB1LE_0LC0LE_0LG1RD_0RE1LB_1LF0RC_0LA0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RE_0RG1LD_0LE1RB_1RF0LC_0RA0RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=011110 d1a=- *)
Lemma sbc7_15840_06 : ~halts (TM_from_str "1RB1LE_0LC0LE_0RE0LD_1LB0RC_1RF0LA_1RD1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [0;1;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15840_07 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RD1LB_0RA0RE_0RF1RB_1RG1RC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15840_08 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RF1RD_0LA---_1LB0LG_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15840_09 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RF1RD_0LE---_0RA1LB_0RG0RF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15840_10 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE---_1LF0RC_0LA0LG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE---_1RF0LC_0RA0RG_1LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15840_11 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15840_12 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15840_13 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15840_14 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
