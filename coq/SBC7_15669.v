(* SBC7_15669.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15669) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15669_00 : ~halts (TM_from_str "1RB1LD_0LC0LB_0LA1RD_0LE---_1RF0RE_0RG1LB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RB_0RA1LD_0RE---_1LF0LE_0LG1RB_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15669_01 : ~halts (TM_from_str "1RB1LD_0LC0LE_0RD1RC_1LE1LF_0LA0RF_1RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RE_0LD1LC_1RE1RF_0RA0LF_1LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15669_02 : ~halts (TM_from_str "1RB1LD_0LC0LF_---0LD_1RE1RG_0RF0LC_1RG0RE_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15669_03 : ~halts (TM_from_str "1RB1LD_0LC0LF_0RD1RC_0LE1RB_0RF0LG_1LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_0LD1LC_0RE1LB_0LF0RG_1RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15669_04 : ~halts (TM_from_str "1RB1LD_0LC0LF_0RD1RC_1LE0RE_0LA0LF_0RA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_0LD1LC_1RE0LE_0RA0RF_0LA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15669_05 : ~halts (TM_from_str "1RB1LD_0LC0LF_0RD1RC_1LE1LA_0LA0RB_0LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_0LD1LC_1RE1RA_0RA0LB_0RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15669_06 : ~halts (TM_from_str "1RB1LD_0LC0LF_0RD1RC_1LE1LA_0LA0RG_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_0LD1LC_1RE1RA_0RA0LG_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15669_07 : ~halts (TM_from_str "1RB1LD_0LC0LF_1RD1LB_0RE0RF_1LB1RC_0RA1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15669_08 : ~halts (TM_from_str "1RB1LD_0LC0LF_1RE0LD_1LB1LF_0LF0RC_1LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RF_1LE0RD_1RB1RF_0RF0LC_1RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15669_09 : ~halts (TM_from_str "1RB1LD_0LC0LG_0RD1RC_1LE0LF_0LA1RB_0RG---_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_0LD1LC_1RE0RF_0RA1LB_0LG---_0LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15669_10 : ~halts (TM_from_str "1RB1LD_0LC0LG_0RD1RC_1LE0RE_0LA0LF_0RA---_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_0LD1LC_1RE0LE_0RA0RF_0LA---_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15669_11 : ~halts (TM_from_str "1RB1LD_0LC0LG_0RD1RC_1LE0RE_0LA0LF_0RA---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_0LD1LC_1RE0LE_0RA0RF_0LA---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15669_12 : ~halts (TM_from_str "1RB1LD_0LC0LG_0RD1RC_1LE0RE_0LA0LF_0RG---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_0LD1LC_1RE0LE_0RA0RF_0LG---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15669_13 : ~halts (TM_from_str "1RB1LD_0LC0LG_0RD1RC_1LE1LF_0LA0RB_1RB---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_0LD1LC_1RE1RF_0RA0LB_1LB---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15669_14 : ~halts (TM_from_str "1RB1LD_0LC0LG_0RD1RC_1LE1LF_0LA0RB_1RB---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RG_0LD1LC_1RE1RF_0RA0LB_1LB---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
