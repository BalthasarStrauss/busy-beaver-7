(* SBC7_19668.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19668) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_00 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_0LA0RA_1RE1RB_1RG1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_01 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_0LA0RA_1RE1RB_1RG1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_02 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_0LA0RG_1RE1RB_1RG1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19668_03 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_1LA1LB_0LA---_0LG0RF_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19668_04 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0LG_0LA0RD_1LF0RB_1LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD0RG_0RA0LD_1RF0LB_1RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19668_05 : ~halts (TM_from_str "1RB1LE_0RC0LC_0LD0RE_0LA---_1LF1RG_0LA0RB_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_0RD0LE_0RA---_1RF1LG_0RA0LB_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_06 : ~halts (TM_from_str "1RB1LE_0RC0LC_0LD0RE_1RE---_1LF0RG_0LB0LA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_0RD0LE_1LE---_1RF0LG_0RB0RA_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_07 : ~halts (TM_from_str "1RB1LE_0RC0LC_0LD0RE_1RE---_1LF1RG_0LB0LA_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_0RD0LE_1LE---_1RF1LG_0RB0RA_0LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_08 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA---_1LF0RG_0LB---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA---_1RF0LG_0RB---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_09 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA---_1LF1RG_0LB0RA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA---_1RF1LG_0RB0LA_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_10 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA---_1LF1RG_0LB0RE_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA---_1RF1LG_0RB0LE_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_11 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA0LB_0LF0RG_1RC---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA0RB_0RF0LG_1LC---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_12 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA0LG_1LF0RD_0LB---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA0RG_1RF0LD_0RB---_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_13 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA0RD_1LF0RD_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA0LD_1RF0LD_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19668_14 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA0RD_1LF0RD_0RG---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA0LD_1RF0LD_0LG---_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
