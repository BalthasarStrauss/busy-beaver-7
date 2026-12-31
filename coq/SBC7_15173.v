(* SBC7_15173.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15173) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_15173_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_0LA0LE_---1LF_0LG0RC_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_15173_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RA0LE_0LA1LF_0LD0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15173_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF1LA_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15173_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_1RA1RF_1RB0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15173_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RF0LD_1LE1LB_0RD0LF_0LC1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LF0RD_1RE1RB_0LD0RF_0RC1LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15173_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RF0LD_1LE1LF_0LC0LE_0RA0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LF0RD_1RE1RF_0RC0RE_0LA0LD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15173_06 : ~halts (TM_from_str "1RB0RG_1LC0RB_1RE0LD_1LA1RG_1LE0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_1LE0RD_1RA1LG_1RE0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15173_07 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LE1LD_0RB0LG_1RD1LF_0LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_0RE1RD_0LB0RG_1LD1RF_0RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15173_08 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LF0RD_1LA0RE_1LA---_0RG0LE_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_0RF0LD_1RA0LE_1RA---_0LG0RE_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15173_09 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LF0RD_1LA0RE_1LA---_0RG0LE_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_0RF0LD_1RA0LE_1RA---_0LG0RE_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15173_10 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LF0RD_1LA1LE_0RC---_0RG0LD_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_0RF0LD_1RA1RE_0LC---_0LG0RD_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15173_11 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LF1LD_0RE---_1LA0RE_0RG0LE_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_0RF1RD_0LE---_1RA0LE_0LG0RE_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15173_12 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LG0RD_0LG1LE_0LF---_0RB0LD_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_0RG0LD_0RG1RE_0RF---_0LB0RD_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15173_13 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RD0LD_0LE---_1LF0LG_1RA1RE_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15173_14 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RD0LD_0LE---_1LF0LG_1RA1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
