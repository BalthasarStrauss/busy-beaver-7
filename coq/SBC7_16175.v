(* SBC7_16175.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16175) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16175_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1LB_0LF0RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1RB_0RF0LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16175_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1LB_0LF0RC_1RG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1RB_0RF0LC_1LG0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16175_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1LB_0LF1LB_1RG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1RB_0RF1RB_1LG0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16175_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1RB_0LF---_1LC0RE_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1LB_0RF---_1RC0LE_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16175_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1RB_0LF---_1LC0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1LB_0RF---_1RC0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16175_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1RB_0LF---_1LC1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1LB_0RF---_1RC1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16175_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1RB_0LF---_1LC1LG_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1LB_0RF---_1RC1RG_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16175_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1RB_0LF---_1RE1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1LB_0RF---_1LE1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16175_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1RB_0LF---_1RG1LC_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1LB_0RF---_1LG1RC_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16175_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LA1RB_0LF1LB_1RG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RA1LB_0RF1RB_1LG0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16175_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LE1RB_0RF1LC_0LA0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_0RE1LB_0LF1RC_0RA0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_16175_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA0LC_1LC0LF_0RA---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA0RC_1RC0RF_0LA---_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_16175_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA0LC_1LC0LF_0RA---_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA0RC_1RC0RF_0LA---_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_16175_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA0LC_1LC1LF_0RG---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA0RC_1RC1RF_0LG---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16175_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA1RE_1LC0LF_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA1LE_1RC0RF_0LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
