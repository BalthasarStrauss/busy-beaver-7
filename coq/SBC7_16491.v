(* SBC7_16491.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16491) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16491_00 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_0RE1LC_1LF0RF_1LC0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RB_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16491_01 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_0RE1LC_1LF0RF_1LC0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RB_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16491_02 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_0RE1LC_1LF0RF_1LC0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RB_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16491_03 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RF1RD_0RE0RG_1LB0LE_0RA---_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16491_04 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RF1RD_1RE0RG_0LB0LB_0RA---_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16491_05 : ~halts (TM_from_str "1RB1LG_0LC1LC_0LA1RD_0RE0LF_1LF0RC_0RB---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RC_0RA1LD_0LE0RF_1RF0LC_0LB---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16491_06 : ~halts (TM_from_str "1RB1LG_0LC1LC_0LA1RD_0RE0LF_1LF0RC_0RB---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RC_0RA1LD_0LE0RF_1RF0LC_0LB---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16491_07 : ~halts (TM_from_str "1RB1LG_0LC1LC_0LA1RD_0RE0LF_1LF0RC_0RB---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RC_0RA1LD_0LE0RF_1RF0LC_0LB---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16491_08 : ~halts (TM_from_str "1RB1LG_0LC1LD_0LA0RD_1RE0LC_1LE0LF_1LD1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0RA0LD_1LE0RC_1RE0RF_1RD1LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16491_09 : ~halts (TM_from_str "1RB1LG_0LC1LD_0LA0RD_1RE0LC_1LF1RB_1LD0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0RA0LD_1LE0RC_1RF1LB_1RD0RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16491_10 : ~halts (TM_from_str "1RB1LG_0LC1LD_0LF1RD_0RE0RB_1LF1RB_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0RF1LD_0LE0LB_1RF1LB_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16491_11 : ~halts (TM_from_str "1RB1LG_0LC1LD_0LF1RD_0RE0RB_1LF1RB_0LA---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0RF1LD_0LE0LB_1RF1LB_0RA---_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_16491_12 : ~halts (TM_from_str "1RB1LG_0LC1LD_0RA1LD_1LE0LF_1RF1RA_1LG0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0LA1RD_1RE0RF_1LF1LA_1RG0LE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_16491_13 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LA1LB_1RD0RE_1LC0RF_1RC0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1RA1RB_1LD0LE_1RC0LF_1LC0LB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16491_14 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LC1LA_0RF0LE_1RD0LA_0RC0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1RC1RA_0LF0RE_1LD0RA_0LC0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
