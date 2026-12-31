(* SBC7_16493.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16493) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16493_00 : ~halts (TM_from_str "1RB1LG_0LC1LG_0RA1RD_0RE0LF_1LF0LC_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RG_0LA1LD_0LE0RF_1RF0RC_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16493_01 : ~halts (TM_from_str "1RB1LG_0LC1LG_0RD1RD_0RE0LF_1LF1RB_0LA---_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RG_0LD1LD_0LE0RF_1RF1LB_0RA---_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16493_02 : ~halts (TM_from_str "1RB1LG_0LC1LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16493_03 : ~halts (TM_from_str "1RB1LG_0LC1RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16493_04 : ~halts (TM_from_str "1RB1LG_0LC1RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16493_05 : ~halts (TM_from_str "1RB1LG_0LC1RA_0RG0LD_0LE1LF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LA_0LG0RD_0RE1RF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16493_06 : ~halts (TM_from_str "1RB1LG_0LC1RA_1RD0RB_1RE0LE_0LF0RC_1LA1RF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16493_07 : ~halts (TM_from_str "1RB1LG_0LC1RB_1RB1RD_0RE0LF_1LF0RB_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LB_1LB1LD_0LE0RF_1RF0LB_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16493_08 : ~halts (TM_from_str "1RB1LG_0LC1RB_1RD0RB_0RE0LF_1LF0RB_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LB_1LD0LB_0LE0RF_1RF0LB_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16493_09 : ~halts (TM_from_str "1RB1LG_0LC1RB_1RD1RD_0RE0LF_1LF0RB_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LB_1LD1LD_0LE0RF_1RF0LB_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16493_10 : ~halts (TM_from_str "1RB1LG_0LC1RC_1RD0RB_1RE0LE_0LF0RC_1LA1RF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16493_11 : ~halts (TM_from_str "1RB1LG_0LC1RC_1RD1LC_0RF0LE_0LA0RC_1LE0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LC_1LD1RC_0LF0RE_0RA0LC_1RE0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16493_12 : ~halts (TM_from_str "1RB1LG_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RA---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16493_13 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LA1RD_0LB---_0RF0LC_1LC0RC_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LE_0RA1LD_0RB---_0LF0RC_1RC0LC_0RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16493_14 : ~halts (TM_from_str "1RB1LG_0LC1RE_0RE0LD_1LA0LG_1RF0RB_1LC1RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
