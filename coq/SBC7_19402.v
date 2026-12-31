(* SBC7_19402.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19402) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19402_00 : ~halts (TM_from_str "1RB1LC_0LC0RB_0RE0LD_1LA---_0RF0LB_1LG0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LB_0LE0RD_1RA---_0LF0RB_1RG0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19402_01 : ~halts (TM_from_str "1RB1LC_0LC0RB_0RE0LD_1LA---_1RF0LB_1LC1LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LB_0LE0RD_1RA---_1LF0RB_1RC1RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19402_02 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RD_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LD_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19402_03 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RD_0LA0RF_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LD_0RA0LF_0RG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19402_04 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RD_0LA1RF_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LD_0RA1LF_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19402_05 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RF_0LA0LG_1LA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LF_0RA0RG_1RA0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19402_06 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RF_0LA0LG_1LA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LF_0RA0RG_1RA1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19402_07 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RF_0LA0LG_1LA1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LF_0RA0RG_1RA1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19402_08 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RF_0LA0LG_1LA1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LF_0RA0RG_1RA1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19402_09 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RF_0LA0LG_1LA1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LF_0RA0RG_1RA1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19402_10 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RF_0LA0LG_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LF_0RA0RG_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19402_11 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RF_0LA1LG_1LA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LF_0RA1RG_1RA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19402_12 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RF_0LA1RF_1LA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LF_0RA1LF_1RA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19402_13 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RF_0LA1RG_1LA0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LF_0RA1LG_1RA0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19402_14 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE1RD_0RE0RB_1LF0RC_0LA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE1LD_0LE0LB_1RF0LC_0RA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
