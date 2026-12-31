(* SBC7_15844.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15844) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15844_00 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE1RF_1LC0RC_---1LB_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE1LF_1RC0LC_---1RB_0LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15844_01 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE1RF_1LC0RC_---1LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE1LF_1RC0LC_---1RG_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15844_02 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE1RF_1LC0RC_0RB1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE1LF_1RC0LC_0LB1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15844_03 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LD0RB_1RE1LF_0RF---_1LC0RA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RD0LB_1LE1RF_0LF---_1RC0LA_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15844_04 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LF1RD_0RE0LB_1LC0RC_1RB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RF1LD_0LE0RB_1RC0LC_1LB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15844_05 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LG1RD_0RE---_0LF0RB_1RC1LA_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1RG1LD_0LE---_0RF0LB_1LC1RA_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15844_06 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RB1RD_0RE---_1LF0RF_0LA0RB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1LB1LD_0LE---_1RF0LF_0RA0LB_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15844_07 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RB1RD_0RE---_1LF1LC_0LA0RB_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1LB1LD_0LE---_1RF1RC_0RA0LB_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15844_08 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RD0RB_0RE---_1LF1LG_0LA1RB_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1LD0LB_0LE---_1RF1RG_0RA1LB_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15844_09 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15844_10 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RF1RD_0LA0LB_1LB0RB_0RE0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1LF1LD_0RA0RB_1RB0LB_0LE0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15844_11 : ~halts (TM_from_str "1RB1LE_0LC0RA_0RE1RD_0RC0LB_1LF1LD_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_0LE1LD_0LC0RB_1RF1RD_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_15844_12 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LG_0LF0LA_0RG1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RG_0RF0RA_0LG1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_15844_13 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LG_0LF0LB_0LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RG_0RF0RB_0RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15844_14 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA1RD_1RC---_0LF0LC_0LG0RA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA1LD_1LC---_0RF0RC_0RG0LA_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
